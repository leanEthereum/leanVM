module

public import ProverAsm.Bus.X64.Sort.SmallP.Facts

/-!
# `small_sort_general<(usize, Placement)>`: the entry

`entry_step`: below `2` elements the return, the slice sorted as it is; else the presort, from `8` elements `s8`,
below `s2`, the scratch's two halves' regions born on the stack below the frame (`fresh_born`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_mul (a b : Sym) : (Sym.bin .mul .W64 a b).eval E = a.eval E * b.eval E := by
  show BinOp.apply .mul .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_shr1 (a : Sym) : (Sym.bin .shr .W64 a (.lit 1)).eval E = a.eval E >>> 1 := Coarsen.shr1 _

/-- `24 x`, as `x24` computes it. -/
theorem ev_x24 (x : Sym) : (x24 x).eval E = x.eval E * BitVec.ofNat 64 24 := by
  simp only [x24, x3, x8, ev_add, ev_mul, ev_lit]
  rw [BitVec.mul_assoc, show BitVec.ofNat 64 24 = BitVec.ofNat 64 8 + BitVec.ofNat 64 8 * BitVec.ofNat 64 2 by decide,
    BitVec.mul_add]

/-- `h = n / 2`. -/
theorem ev_hS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    hS.eval E = BitVec.ofNat 64 (n / 2) := by
  show (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = _
  rw [ev_shr1, ev_var, h4]
  apply BitVec.eq_of_toNat_eq
  rw [Coarsen.floor_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega)]

/-- `24 h`. -/
theorem ev_x24hS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (x24 hS).eval E = BitVec.ofNat 64 (24 * (n / 2)) := by
  rw [ev_x24, ev_hS h4 hn, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- A frame pointer: region 0's base plus `o`. -/
theorem ev_ptr0 {b : BitVec 64} {n : Nat} (h0 : E.regions[0]? = some (b, n)) (o : Int) :
    (Sym.ptr 0 o).eval E = b + BitVec.ofInt 64 o := by
  show E.base 0 + _ = _
  rw [Env.base_eq h0]

end

/-- The scratch, `1192` bytes below RSP: `1152` below the frame's base. -/
theorem sp_eq (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 40 + BitVec.ofInt 64 (-1152) = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- A scratch byte, from the frame's base. -/
theorem sp_off (m0 : MachineData) (j : Nat) :
    rspOf m0 - BitVec.ofNat 64 40 + BitVec.ofInt 64 (-1152 + (j : Int)) = sp m0 + BitVec.ofInt 64 (j : Int) := by
  rw [← sp_eq, BitVec.add_assoc, BitVec.ofInt_add]

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData}

/-- `v[h]`'s address. -/
theorem ev_vH {n : Nat} (h5 : E.vars 5 = reg m0 .rdi) (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    vH.eval E = el (reg m0 .rdi) (n / 2) := by
  rw [vH, ev_add, ev_var, h5, ev_x24hS h4 hn]

/-- The scratch's address, from the frame's base. -/
theorem ev_spS (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) : spS.eval E = sp m0 := by
  rw [spS, ev_ptr0 h0, sp_eq]

/-- The scratch's `[h]`. -/
theorem ev_spH {n : Nat} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .add .W64 spS (x24 hS)).eval E = el (sp m0) (n / 2) := by
  rw [ev_add, ev_spS h0, ev_x24hS h4 hn]

/-- `x + c`. -/
theorem ev_addL (x : Sym) (c : Nat) : (addL x c).eval E = x.eval E + BitVec.ofNat 64 c := by
  rw [addL, ev_add, ev_lit]

end

/-- The scratch as a byte of the stack below the frame. -/
theorem sp_stack {m0 : MachineData} {S : Nat} (hS : 1192 ≤ S) (hS0 : S ≤ (rspOf m0).toNat) :
    sp m0 = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 1192) := by
  apply BitVec.eq_of_toNat_eq
  rw [sp, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0, rsp_sub (by omega)]
  omega

theorem sp_toNat {m0 : MachineData} (hS0 : 1192 ≤ (rspOf m0).toNat) : (sp m0).toNat = (rspOf m0).toNat - 1192 :=
  rsp_sub hS0

/-- The scratch's `[0..j)` and `[j..)`, `sz ≤ 24 j` bytes each, are apart. -/
theorem sp_apart {m0 : MachineData} (hS0 : 1192 ≤ (rspOf m0).toNat) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    {j sz : Nat} (hj : 24 * j ≤ 1152) (hsz : sz ≤ 24 * j) :
    Apart (sp m0) sz (sp m0 + BitVec.ofNat 64 (24 * j)) sz ∧
      Apart (sp m0 + BitVec.ofNat 64 (24 * j)) sz (sp m0) sz := by
  unfold Apart
  rw [toNat_add_ofNat _ _ (by rw [sp_toNat hS0]; omega)]
  omega

/-- The scratch is 16-aligned. -/
theorem sp_align {m0 : MachineData} (hal : (rspOf m0).toNat % 16 = 8) (hS0 : 1192 ≤ (rspOf m0).toNat) :
    (sp m0).toNat % 16 = 0 := by
  rw [sp_toNat hS0]; omega

/-- `alignFact 3 16`: region 3's base 16-aligned. -/
theorem align3 [Kraken.Labels] {env : Env} {b : BitVec 64} {n : Nat} (hb : env.regions[3]? = some (b, n))
    (hal : b.toNat % 16 = 0) : ((alignFact 3 16).1.eval env).toNat < (alignFact 3 16).2 := by
  show (BinOp.apply .and .W64 ((Sym.ptr 3 0).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr 3 0).eval env = b + BitVec.ofInt 64 0 by show env.base 3 + _ = _; rw [Env.base_eq hb]]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A comparison's index, `0` or `3`, is below `4`. -/
theorem t3_lt [Kraken.Labels] (env : Env) (c : SBool) : ((t3 c).eval env).toNat < 4 := by
  show (BinOp.apply .add .W64 ((bitS c).eval env)
    (BinOp.apply .mul .W64 ((bitS c).eval env) (BitVec.ofNat 64 2))).toNat < 4
  show (BinOp.apply .add .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval env = true then BitVec.ofNat 64 1 else
    BitVec.ofNat 64 0)) (BinOp.apply .mul .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c.eval env = true then
    BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 2))).toNat < 4
  cases c.eval env <;> decide

/-- No byte lies in no range. -/
theorem noLim0 [Kraken.Labels] {env : Env} {a : BitVec 64} : ¬InLim env [] a := fun ⟨_, hq, _⟩ => by cases hq

/-- The frame's range in two environments with one frame. -/
theorem frD_move [Kraken.Labels] {env env' : Env} {a : BitVec 64} {b : BitVec 64}
    (h : env.regions[0]? = some (b, 48)) (h' : env'.regions[0]? = some (b, 48)) (ha : InLim env frD a) :
    InLim env' frD a := by
  obtain ⟨q, hq, b1, n1, hb1, h1, h2⟩ := ha
  simp only [frD, List.mem_singleton] at hq
  subst hq
  rw [h, Option.some.injEq, Prod.mk.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  exact ⟨_, List.mem_singleton_self _, _, _, h', h1, h2⟩

theorem ww_edge {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ' A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h; exact h.1.1.2

theorem ww_exit {fsz : Nat} {A : Cut} {Sy : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A Sy a lim = true) : writesWithin Sy lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h; exact h.2

/-- A list of at most one element is sorted. -/
theorem pairwise_short {L : List T} (h : L.length < 2) : L.Pairwise Le := by
  match L, h with
  | [], _ => exact .nil
  | [_], _ => exact List.pairwise_singleton _ _

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- Where a run ends. -/
abbrev DoneP (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : MachineState → Prop :=
  Done rt S σ TripleAt 24 (List.Pairwise Le) xs m0

/-- Where a run ends: at its return. The one stop entry the code calls, `panic_on_ord_violation`, is never reached
(`od_step`). -/
abbrev DoneN (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : MachineState → Prop :=
  DoneS NoStop rt S σ TripleAt 24 (List.Pairwise Le) xs m0

/-- The length, as the entry has it. -/
theorem rsi_eq (hpre : Pre rt S σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← hpre.1.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre rt S σ xs m0) : 24 * xs.length < 2 ^ 64 := by
  have := slice_end hpre.1; omega

/-- The slice, the one area of the cuts' regions not born. -/
theorem slice_area (hpre : Pre rt S σ xs m0) :
    ∀ x ∈ [(reg m0 .rdi, 24 * xs.length)], OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := fun x hx => by
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨(slice_facts hpre.1).1, ElemsAt.mapped tripleAt_mapped hpre.1.2.1⟩

/-- **At the entry.** -/
theorem entry_at' (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) :
    AtP k S xs m0 entry (fun _ d => d.df = false) (g0 m0 40) ⟨m0, Host.addrOf k⟩ :=
  have h := entry_at (k := k) hpre.1 (show 40 ≤ S by omega)
  ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame.mono fun _ ha => ha.elim (fun h => absurd h noLim0) .inr, h.outer,
    h.born, h.p⟩

/-- **The runtime and the slice across a leaf** that writes the frame only. -/
theorem base_leaf (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 48))
    (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limF = true) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs := by
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre.1 (show 40 ≤ S by omega) tripleAt_local hA hrs0 hm hw rfl hinv rfl hv
  exact ⟨⟨hm.df.trans hdf, hinv'⟩, hv'⟩


/-! ## The presort cuts' regions -/

omit [Host] in
/-- A presort cut's region beyond the frame: `v[0..)`, `v[h..)`, the scratch's `[0..)`, its `[h..)`. -/
theorem rs5_get {B : Cut2} {g' : Nat → BitVec 64} {sz r n : Nat} {b : BitVec 64} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ rest) (hr : 1 ≤ r) (hr4 : r ≤ 4)
    (hb : (B.regions g')[r]? = some (b, n)) :
    n = sz ∧ (r = 1 ∧ b = g' 5 ∨ r = 2 ∧ b = g' 18 ∨ r = 3 ∧ b = g' 19 ∨ r = 4 ∧ b = g' 20) := by
  rw [Cut.regions_get, hrs] at hb
  rcases r with _ | _ | _ | _ | _ | r
  · omega
  rotate_right
  · omega
  all_goals simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hb
  · exact ⟨hb.2.symm, .inl ⟨rfl, hb.1.symm⟩⟩
  · exact ⟨hb.2.symm, .inr (.inl ⟨rfl, hb.1.symm⟩)⟩
  · exact ⟨hb.2.symm, .inr (.inr (.inl ⟨rfl, hb.1.symm⟩))⟩
  · exact ⟨hb.2.symm, .inr (.inr (.inr ⟨rfl, hb.1.symm⟩))⟩

omit [Host] in
/-- A cut's region past the presort's: an element at a ghost of `gs`. -/
theorem rsX_get {B : Cut2} {g' : Nat → BitVec 64} {sz r n : Nat} {b : BitVec 64} {gs : List Nat}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ gs.map (·, 24)) (hr : 5 ≤ r)
    (hb : (B.regions g')[r]? = some (b, n)) : n = 24 ∧ ∃ j ∈ gs, b = g' j := by
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega),
    List.getElem?_map] at hb
  cases h : gs[r - [fr, (5, sz), (18, sz), (19, sz), (20, sz)].length]? with
  | none => rw [h] at hb; cases hb
  | some j =>
    rw [h] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.2.symm, j, List.mem_of_getElem? h, hb.1.symm⟩

omit [Host] in
/-- A region of such a cut not born is read-only. -/
theorem ro_of {B : Cut2} {sz r : Nat} {gs : List Nat}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ gs.map (·, 24)) (hborn : B.born = [3, 4])
    (hro : B.ro = [1, 2] ++ List.range' 5 gs.length) (hr : 1 ≤ r) (hlt : r < B.rs.length) (hb : r ∉ B.born) :
    r ∈ B.ro := by
  rw [hro]; rw [hborn] at hb; rw [hrs] at hlt
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1]
  omega

/-- A presort cut's regions in its environment. -/
theorem regs_s {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {sz : Nat} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ rest) :
    (B.envAt k g' d).regions[0]? = some (g' 17, 48) ∧ (B.envAt k g' d).regions[1]? = some (g' 5, sz) ∧
      (B.envAt k g' d).regions[2]? = some (g' 18, sz) ∧ (B.envAt k g' d).regions[3]? = some (g' 19, sz) ∧
      (B.envAt k g' d).regions[4]? = some (g' 20, sz) := by
  have h : ∀ r, (B.envAt k g' d).regions[r]? = (B.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get B.toCut g'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [h, hrs]; rfl)

/-- The ghosts after the entry's edge to a presort cut. -/
abbrev gE (k : Nat) (m0 : MachineData) : Nat → BitVec 64 := gOf σS (entry.envAt k (g0 m0 40) m0)

/-- Their values: `n`, `v`, the frame's base, `v[h]`, the scratch, the scratch's `[h]`. -/
theorem gE_eq (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) :
    gE k m0 4 = BitVec.ofNat 64 xs.length ∧ gE k m0 5 = reg m0 .rdi ∧
      gE k m0 17 = rspOf m0 - BitVec.ofNat 64 40 ∧ gE k m0 18 = el (reg m0 .rdi) (hl xs) ∧ gE k m0 19 = sp m0 ∧
      gE k m0 20 = el (sp m0) (hl xs) := by
  have hA := entry_at' (k := k) hpre hSt
  have hlb := len_bound hpre
  have e4 : g0 m0 40 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have e5 : g0 m0 40 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hE0 : (entry.envAt k (g0 m0 40) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by
    show some (g0 m0 40 17, 48) = _; rw [g0_17]
  exact ⟨e4, e5, g0_17, ev_vH e5 e4 (by omega), ev_spS hE0, ev_spH hE0 e4 (by omega)⟩

/-- **A presort cut's regions are new**: `v[0..)` and `v[h..)` in the slice, the scratch's two parts born on the stack
below the frame. -/
theorem s_hx (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {sz : Nat}
    {gs : List Nat} (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ gs.map (·, 24))
    (hborn : B.born = [3, 4]) (hsz : 24 ≤ sz)
    (hsz1 : sz ≤ 96) (hn : 24 * hl xs + sz ≤ 24 * xs.length) (g5 : g' 5 = reg m0 .rdi)
    (g18 : g' 18 = el (reg m0 .rdi) (hl xs)) (g19 : g' 19 = sp m0) (g20 : g' 20 = el (sp m0) (hl xs))
    (hgs : ∀ j ∈ gs, ∃ i < xs.length, g' j = el (reg m0 .rdi) i) :
    ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) → 0 < n ∧
      (r ∉ B.born → ∃ x ∈ [(reg m0 .rdi, 24 * xs.length)], ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o) ∧
      (r ∈ B.born → ∃ o, o + n ≤ S - 40 ∧ b = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 o) := by
  obtain ⟨hS0, -⟩ := stack_bounds hpre.1
  have hsp := sp_stack (m0 := m0) hSt hS0
  have h32 := hpre.2
  intro r b n hr hb
  by_cases hr4 : 4 < r
  · obtain ⟨rfl, j, hj, rfl⟩ := rsX_get hrs (by omega) hb
    obtain ⟨i, hi, e⟩ := hgs j hj
    refine ⟨by omega, fun _ => ⟨_, List.mem_singleton_self _, 24 * i,
      by show 24 * i + 24 ≤ 24 * xs.length; omega, e⟩, fun h => ?_⟩
    rw [hborn] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨rfl, h⟩ := rs5_get hrs hr (by omega) hb
  rw [hborn]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by omega, fun _ => ⟨_, List.mem_singleton_self _, 0, by show 0 + n ≤ 24 * xs.length; omega, ?_⟩,
      fun h => absurd h (by decide)⟩
    rw [g5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact ⟨by omega, fun _ => ⟨_, List.mem_singleton_self _, 24 * hl xs,
      by show 24 * hl xs + n ≤ 24 * xs.length; omega, g18⟩, fun h => absurd h (by decide)⟩
  · exact ⟨by omega, fun h => absurd (by decide) h, fun _ => ⟨S - 1192, by omega, by rw [g19, hsp]⟩⟩
  · exact ⟨by omega, fun h => absurd (by decide) h,
      fun _ => ⟨S - 1192 + 24 * hl xs, by omega, by rw [g20, hsp]; exact addr_add _ _ _⟩⟩

/-- **A presort cut's regions are apart**: only the scratch's two parts need it. -/
theorem s_hap (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {sz : Nat}
    {gs : List Nat} (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ gs.map (·, 24))
    (hborn : B.born = [3, 4]) (hro : B.ro = [1, 2] ++ List.range' 5 gs.length)
    (hsz2 : sz ≤ 24 * hl xs) (g19 : g' 19 = sp m0) (g20 : g' 20 = el (sp m0) (hl xs)) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → (r ∈ B.born ↔ r2 ∈ B.born) →
      Apart b n b2 n2 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hap := sp_apart (m0 := m0) (by omega) hS1 (j := hl xs) (by omega) hsz2
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro' hbb
  by_cases h3 : r ∈ B.born
  · have h3' := hbb.1 h3
    rw [hborn] at h3 h3'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 h3'
    obtain ⟨rfl, e1⟩ := rs5_get hrs hr (by omega) hb
    obtain ⟨rfl, e2⟩ := rs5_get hrs hr2 (by omega) hb2
    rcases h3 with rfl | rfl <;> rcases h3' with rfl | rfl
    · exact absurd rfl hne
    · simp only [OfNat.ofNat_ne_one, false_and, Nat.succ_ne_self, true_and, false_or, or_false,
        Nat.reduceEqDiff] at e1 e2
      rw [e1, e2, g19, g20]; exact hap.1
    · simp only [OfNat.ofNat_ne_one, false_and, Nat.succ_ne_self, true_and, false_or, or_false,
        Nat.reduceEqDiff] at e1 e2
      rw [e1, e2, g19, g20]; exact hap.2
    · exact absurd rfl hne
  · have k1 := ro_of hrs hborn hro hr (regions_lt (B := B.toCut) hb) h3
    have k2 := ro_of hrs hborn hro hr2 (regions_lt (B := B.toCut) hb2) fun h => h3 (hbb.2 h)
    exact (hro'.elim (· k1) (· k2)).elim

/-- **From the entry to a presort cut**: at `s2` or `s8`, `v[0..)` and `v[h..)` (regions 1, 2) the slice's, the
scratch's `[0..)` and `[h..)` (regions 3, 4) born `S - 1192` and `S - 1192 + 24 h` bytes into the stack. -/
theorem to_s (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {st' : MachineState} {Sy : SState} (hm : Match (entry.envAt k (g0 m0 40) m0) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σS entry B 1 Sy limF = true) {sz : Nat}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)]) (hborn : B.born = [3, 4]) (hro : B.ro = [1, 2])
    (hd : B.dirty = frD) (hsz : 24 ≤ sz) (hsz1 : sz ≤ 96) (hn : 24 * hl xs + sz ≤ 24 * xs.length)
    (hsz2 : sz ≤ 24 * hl xs)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gE k m0) st'.data) =
      (B.envAt k (gE k m0) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gE k m0) st'.data)).toNat < q.2)
    (hP : P (gE k m0) st'.data) :
    AtP k S xs m0 B P (gE k m0) st' := by
  have hA := entry_at' (k := k) hpre hSt
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, g5, g17, g18, g19, g20⟩ := gE_eq (k := k) hpre hSt
  have hE0 : (entry.envAt k (g0 m0 40) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by
    show some (g0 m0 40 17, 48) = _; rw [g0_17]
  have h0 : (B.envAt k (gE k m0) st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by
    rw [(regs_s (rest := []) hrs).1, g17]
  refine hA.next hm hpc hok (fresh_born hpre.1 (show 40 ≤ S by omega) (slice_area hpre) hk h0
      (s_hx (gs := []) hpre hSt (by rw [hrs]; rfl) hborn hsz hsz1 hn g5 g18 g19 g20 (fun _ h => by cases h))
      (s_hap (gs := []) hpre hSt (by rw [hrs]; rfl) hborn (by rw [hro]; rfl) hsz2 g19 g20)) hal hbd
    (fun a h => h.elim (fun h => .inl ?_) .inr) hP
  rw [hd]
  rcases inLim_append.mp h with h | h <;> exact frD_move hE0 h0 h

end

/-! ## The presort cuts' aliases and bounds -/

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData} {n : Nat}

/-- The scratch's words: RSP plus a literal, the scratch's region `3`. -/
theorem al_spWords (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hb3 : E.base 3 = sp m0)
    (w : Nat) : ∀ q ∈ spWords w, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [spWords, List.mem_map, List.mem_range] at hq
  obtain ⟨j, -, rfl⟩ := hq
  show E.base 0 + BitVec.ofInt 64 (-1152 + ((8 * j : Nat) : Int)) = E.base 3 + _
  rw [Env.base_eq h0, sp_off, hb3]
  simp only [spAt, Nat.cast_mul, Nat.cast_ofNat]

/-- `s8`'s aliases. -/
theorem al_s8 (hn : n < 2 ^ 64) (h4 : E.vars 4 = BitVec.ofNat 64 n) (h5 : E.vars 5 = reg m0 .rdi)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hb1 : E.base 1 = reg m0 .rdi)
    (hb2 : E.base 2 = el (reg m0 .rdi) (n / 2)) (hb3 : E.base 3 = sp m0) (hb4 : E.base 4 = el (sp m0) (n / 2)) :
    ∀ q ∈ s8.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [s8, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hq
  all_goals first
    | exact al_spWords h0 hb3 96 q hq
    | (simp only [ev_var, ev_addL, ev_vH h5 h4 hn, ev_spH h0 h4 hn, h5, hb1, hb2, hb4, BitVec.ofInt_ofNat]; done)
    | (simp only [ev_var, ev_vH h5 h4 hn, ev_spH h0 h4 hn, h5, hb1, hb2, hb4, BitVec.ofInt_ofNat];
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])

/-- `s2`'s aliases. -/
theorem al_s2 (hn : n < 2 ^ 64) (h4 : E.vars 4 = BitVec.ofNat 64 n) (h5 : E.vars 5 = reg m0 .rdi)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hb1 : E.base 1 = reg m0 .rdi)
    (hb2 : E.base 2 = el (reg m0 .rdi) (n / 2)) (hb3 : E.base 3 = sp m0) (hb4 : E.base 4 = el (sp m0) (n / 2)) :
    ∀ q ∈ s2.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [s2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with (rfl | rfl | rfl) | hq
  all_goals first
    | exact al_spWords h0 hb3 24 q hq
    | (simp only [ev_var, ev_vH h5 h4 hn, ev_spH h0 h4 hn, h5, hb1, hb2, hb4, BitVec.ofInt_ofNat];
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])

/-- `s8`'s bounds: the scratch 16-aligned, the first comparisons' indices `0` or `3`. -/
theorem bd_s8 {sz : Nat} (h3 : E.regions[3]? = some (sp m0, sz)) (hal : (sp m0).toNat % 16 = 0) :
    ∀ q ∈ s8.bounds, (q.1.eval E).toNat < q.2 := by
  intro q hq
  simp only [s8, bd, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact align3 h3 hal
  all_goals exact t3_lt _ _

/-- `s2`'s bound: the scratch 16-aligned. -/
theorem bd_s2 {sz : Nat} (h3 : E.regions[3]? = some (sp m0, sz)) (hal : (sp m0).toNat % 16 = 0) :
    ∀ q ∈ s2.bounds, (q.1.eval E).toNat < q.2 := by
  intro q hq
  simp only [s2, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rw [hq]
  exact align3 h3 hal

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- A presort cut's environment: `n`, `v`, the frame, the four groups' bases. -/
theorem env_s {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {sz : Nat} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)] ++ rest) (g4 : g' 4 = BitVec.ofNat 64 xs.length)
    (g5 : g' 5 = reg m0 .rdi) (g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 40) (g18 : g' 18 = el (reg m0 .rdi) (hl xs))
    (g19 : g' 19 = sp m0) (g20 : g' 20 = el (sp m0) (hl xs)) :
    (B.envAt k g' d).vars 4 = BitVec.ofNat 64 xs.length ∧ (B.envAt k g' d).vars 5 = reg m0 .rdi ∧
      (B.envAt k g' d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) ∧
      (B.envAt k g' d).base 1 = reg m0 .rdi ∧ (B.envAt k g' d).base 2 = el (reg m0 .rdi) (hl xs) ∧
      (B.envAt k g' d).base 3 = sp m0 ∧ (B.envAt k g' d).base 4 = el (sp m0) (hl xs) ∧
      (B.envAt k g' d).regions[1]? = some (el (reg m0 .rdi) 0, sz) ∧
      (B.envAt k g' d).regions[2]? = some (el (reg m0 .rdi) (hl xs), sz) ∧
      (B.envAt k g' d).regions[3]? = some (sp m0, sz) := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := regs_s (k := k) (g' := g') (d := d) hrs
  have e0 : el (reg m0 .rdi) 0 = reg m0 .rdi := BitVec.add_zero _
  exact ⟨g4, g5, by rw [r0, g17], (Env.base_eq r1).trans g5, (Env.base_eq r2).trans g18,
    (Env.base_eq r3).trans g19, (Env.base_eq r4).trans g20, by rw [r1, g5, e0], by rw [r2, g18], by rw [r3, g19]⟩

/-- A presort cut's aliases and bounds, from its regions and `gE`. -/
theorem s_env (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {B : Cut2} {d : MachineData} {sz : Nat}
    (hrs : B.rs = [fr, (5, sz), (18, sz), (19, sz), (20, sz)]) :
    (B.envAt k (gE k m0) d).vars 4 = BitVec.ofNat 64 xs.length ∧ (B.envAt k (gE k m0) d).vars 5 = reg m0 .rdi ∧
      (B.envAt k (gE k m0) d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) ∧
      (B.envAt k (gE k m0) d).base 1 = reg m0 .rdi ∧ (B.envAt k (gE k m0) d).base 2 = el (reg m0 .rdi) (hl xs) ∧
      (B.envAt k (gE k m0) d).base 3 = sp m0 ∧ (B.envAt k (gE k m0) d).base 4 = el (sp m0) (hl xs) ∧
      (B.envAt k (gE k m0) d).regions[3]? = some (sp m0, sz) ∧ (sp m0).toNat % 16 = 0 := by
  obtain ⟨g4, g5, g17, g18, g19, g20⟩ := gE_eq (k := k) hpre hSt
  obtain ⟨h4, h5, h0, b1, b2, b3, b4, -, -, r3⟩ := env_s (k := k) (d := d) (rest := []) hrs g4 g5 g17 g18 g19 g20
  have hS0 := (stack_bounds hpre.1).1
  exact ⟨h4, h5, h0, b1, b2, b3, b4, r3, sp_align (pre_align hpre.1) (by omega)⟩

/-- **From the entry**: the return below `2` elements; else `s2` or `s8`. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) :
    Eventually (step1 Host.exe) (fun st => DoneN rt S σ xs m0 st ∨ (∃ g, AtP k S xs m0 s2 (PS2 rt σ xs m0) g st) ∨
      ∃ g, AtP k S xs m0 s8 (PS8 rt σ xs m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at' (k := k) hpre hSt
  have hlb := len_bound hpre
  have e4 : g0 m0 40 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have hn : (g0 m0 40 4).toNat = xs.length := by rw [e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (SBool.cmp .ult .W64 (.var 4) (.lit 2)).eval (entry.envAt k (g0 m0 40) m0) = true := hc.1
    simp only [ev_ult, ev_var, ev_lit, Coarsen.envAt_vars, hn, decide_eq_true_eq] at hc1
    obtain ⟨e1, e2, e3, e5⟩ := hA.exit hm hpc okEntryRet0
    obtain ⟨⟨hdf, hinv⟩, hv⟩ := base_leaf hpre hSt hA rfl hA.p hpre.1.1.2.1 hpre.1.2.1 hm (ww_exit okEntryRet0)
    refine .done _ (.inl (.inl ⟨e1, e2, post_of hpre.1 (show 40 ≤ S by omega) hA rfl rfl (lim := [])
      (fun a h => absurd h noLim0) e3 hdf (hA.kept.trans (hm.kept_ro hA.wf))
      (e5.mono fun a h => h.imp_left fun h => inLim_append.mpr (.inl ((inLim_append.mp h).elim id id))) hinv hv
      (List.Perm.refl _) (pairwise_short (by change xs.length < 2 at hc1; exact hc1))⟩))
  · have hc1 : (SBool.cmp .ult .W64 (.var 4) (.lit 8)).eval (entry.envAt k (g0 m0 40) m0) = true := hc.1
    have hc2 : (SBool.cmp .ult .W64 (.var 4) (.lit 2)).eval (entry.envAt k (g0 m0 40) m0) = false := hc.2.1
    simp only [ev_ult, ev_var, ev_lit, Coarsen.envAt_vars, hn, decide_eq_true_eq, decide_eq_false_iff_not] at hc1 hc2
    rw [show (BitVec.ofNat 64 8).toNat = 8 from rfl] at hc1
    rw [show (BitVec.ofNat 64 2).toNat = 2 from rfl] at hc2
    have hh : hl xs = xs.length / 2 := rfl
    obtain ⟨hb, hv⟩ := base_leaf hpre hSt hA rfl hA.p hpre.1.1.2.1 hpre.1.2.1 hm (ww_edge okEntryS2)
    obtain ⟨h4, h5, h0, hb1, hb2, hb3, hb4, h3, hal⟩ := s_env (k := k) (d := st'.data) hpre hSt (B := s2) rfl
    exact .done _ (.inr (.inl ⟨_, to_s hpre hSt hm hpc okEntryS2 rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (al_s2 (by omega) h4 h5 h0 hb1 hb2 hb3 hb4) (bd_s2 h3 hal) ⟨hb, hv, by omega, hc1⟩⟩))
  · have hc1 : (SBool.cmp .ult .W64 (.var 4) (.lit 8)).eval (entry.envAt k (g0 m0 40) m0) = false := hc.1
    simp only [ev_ult, ev_var, ev_lit, Coarsen.envAt_vars, hn, decide_eq_false_iff_not] at hc1
    rw [show (BitVec.ofNat 64 8).toNat = 8 from rfl] at hc1
    have hh : hl xs = xs.length / 2 := rfl
    have h32 := hpre.2
    obtain ⟨hb, hv⟩ := base_leaf hpre hSt hA rfl hA.p hpre.1.1.2.1 hpre.1.2.1 hm (ww_edge okEntryS8)
    obtain ⟨h4, h5, h0, hb1, hb2, hb3, hb4, h3, hal⟩ := s_env (k := k) (d := st'.data) hpre hSt (B := s8) rfl
    exact .done _ (.inr (.inr ⟨_, to_s hpre hSt hm hpc okEntryS8 rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (al_s8 (by omega) h4 h5 h0 hb1 hb2 hb3 hb4) (bd_s8 h3 hal) ⟨hb, hv, by omega⟩⟩))

end

end

end ProverAsm.Bus.X64.Sort.SmallP
