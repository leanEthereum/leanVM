module

public import ProverAsm.Commit.X64.RunLayers.Oct.Kit
public import Elf.X64.Got
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the entry

The entry cut (`Cut2.entry`: the pushes' frame, the captures, `memcpy`'s GOT slot and the shuffle
table as label regions) from `OctPre` (`entry_at`); the walk to `c10` (`entry_step`), where the frame
is realigned and the words the captures point to are regions, and one directive on to `c11`
(`c10_step`), where `sub` and `num_blocks`, which `global` points to, are too.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- `OctPre`'s numbers. -/
theorem pre_nums (h : OctPre S a m0) :
    a.N ≤ 63 ∧ a.layer + 2 < a.N ∧ a.gb < 2 ^ a.layer ∧ a.sub < 2 ^ 64 ∧ a.nb < 2 ^ 64 ∧
      a.e < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧ (a.b + 1) * a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## From the entry to `c10` -/

/-- At `c10`. -/
def P10 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  OctBase S a m0 d ∧ G10 a m0 g

/-- The edge from the entry to `c10`: the frame's base, the captures' pointers. -/
def σE : List (Nat × Sym) :=
  [(20, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1384)),
    (21, .load 1 8 8), (22, .load 1 16 8), (25, .load 1 24 8), (26, .load 1 48 8),
    (27, .load 1 56 8), (28, .load 1 64 8)]

omit [Host] in
theorem eEntry : edgeOkF 18 σE entry c10 4 wEntry.S0 [(0, 0, 48)] = true := by heavy_decide

omit [Host] in
theorem cEntry : [(0, 0, 48)].all (covered σE [] entry c10) = true := by decide

/-- **From the entry to `c10`.** -/
theorem entry_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c10 (P10 S a m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hA := entry_at (k := k) h hS
  have hER : entry.regions (g0 ".LCPI635_0" m0) =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32)] := by
    have := entry_regions (tab := ".LCPI635_0") (k := k) (m0 := m0) (d := m0)
    rw [hrdi] at this; exact this
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb := base_step (lim := [(0, 0, 48)]) hA.p rfl rfl hA.wf hm (by heavy_decide)
    fun x hx => .inr (scr_of_inLim h hS (by show (entry.regions (g0 ".LCPI635_0" m0))[0]? = _; rw [hER]; rfl)
      (.inr (by show (entry.regions (g0 ".LCPI635_0" m0)).length ≤ 4; rw [hER]; simp)) (by decide) hx)
  let env := entry.envAt k (g0 ".LCPI635_0" m0) m0
  have e0 : env.base 0 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show env.base 0 = _ from base_of hER 0]; rfl
  have ecell : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      (Sym.load 1 o 8).eval env = v := fun o v hv ho => by
    show env.load 1 o 8 = v
    rw [load_eq, show env.base 1 = a.env from by rw [show env.base 1 = _ from base_of hER 1]; rfl]
    exact ofNat_word (cell_word h (d := m0) ⟨(pre_parts h).1, SameOutside.refl _ _⟩
      (x := (a.env, 72)) (by simp [offs]) ho hv)
  have hG : G10 a m0 (gOf σE env) := by
    refine ⟨g0_18 (m0 := m0), g0_19 (m0 := m0), ?_, ecell 8 _ (by simp [OctArgs.cells]) (by omega),
      ecell 16 _ (by simp [OctArgs.cells]) (by omega), ecell 24 _ (by simp [OctArgs.cells]) (by omega),
      ecell 48 _ (by simp [OctArgs.cells]) (by omega), ecell 56 _ (by simp [OctArgs.cells]) (by omega),
      ecell 64 _ (by simp [OctArgs.cells]) (by omega)⟩
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0) _) _ = _
    rw [e0]
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, fBase, fTop, Sym.eval]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_zero]
  have hR : c10.regions (gOf σE env) = R10 a m0 := by
    obtain ⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩ := hG
    show [(gOf σE env 17, 56), (gOf σE env 5, 72), (gOf σE env 18, 8), (gOf σE env 19, 32),
      (gOf σE env 20, 1384), (gOf σE env 21, 8), (gOf σE env 22, 16), (gOf σE env 25, 8),
      (gOf σE env 26, 16), (gOf σE env 27, 8), (gOf σE env 28, 8)] = _
    rw [g18, g19, g20, g21, g22, g25, g26, g27, g28,
      show gOf σE env 17 = g0 ".LCPI635_0" m0 17 from rfl, show gOf σE env 5 = g0 ".LCPI635_0" m0 5 from rfl, g0_17,
      show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show m0.regs.get64 .rdi = a.env from hrdi]
    rfl
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have ho := offs_ok h
  refine .done _ ⟨_, hA.nextF (B := c10) hm hpc (k0 := 18) (σ := σE) (p := 4) (lim := [(0, 0, 48)])
    eEntry ?_ ?_ (bnds_ok h hS (base_of hR 4) (base_of hR 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) cEntry hx))
      fun hx => hx.elim) ⟨hb, hG⟩⟩
  · have hg := frame_geom 1384 (m0 := m0) (by omega)
    have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
    have hlen : ∀ {r b n}, (c10.regions (gOf σE env))[r]? = some (b, n) → r < 11 := fun hb =>
      regions_lt (B := c10.toCut) hb
    refine fresh_gen h hS hk (fun r b n hb => ?_)
      (fun r r2 b n b2 n2 hr hne hb hb2 hro hro2 => ?_) (fun r b n hr hb hro i hi => ?_) rfl
    · have hb' := hb
      rw [hR] at hb'
      have hoff : ∀ x ∈ offs a, (b, n) = x → OffOk S a.blk (8 * a.be) m0 (b, n) := fun x hx he => he ▸ ho x hx
      match r, hb' with
      | 0, hb' =>
        cases hb'
        exact .inr ⟨by decide, .inl (by rw [h48]; omega), by rw [h48]; omega,
          stack_mapped h (by rw [h48]; omega) (by rw [h48]; omega)⟩
      | 1, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 2, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 3, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 4, hb' =>
        cases hb'
        exact .inr ⟨by decide, .inl (by omega), by omega, stack_mapped h (by omega) (by omega)⟩
      | 5, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 6, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 7, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 8, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 9, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | 10, hb' => cases hb'; exact .inl ⟨by decide, hoff _ (by simp [offs]) rfl⟩
      | r + 11, hb' => exact absurd (hlen hb) (by omega)
    · have h1 := hlen hb
      have h2 := hlen hb2
      have hro' : r ∉ [1, 2, 3, 5, 6, 7, 8, 9, 10] := hro
      have hro2' : r2 ∉ [1, 2, 3, 5, 6, 7, 8, 9, 10] := hro2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro' hro2'
      obtain rfl : r = 4 := by omega
      obtain rfl : r2 = 0 := by omega
      rw [hR] at hb hb2
      cases hb
      cases hb2
      exact (frame_apart h hS).1
    · have h1 := hlen hb
      have hro' : r ∉ [1, 2, 3, 5, 6, 7, 8, 9, 10] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      obtain rfl : r = 4 := by omega
      rw [hR] at hb
      cases hb
      exact frame_not_out h hS hi
  · intro q hq
    simp only [c10, cellAl11, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hw : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st'.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb (x := (a.env, 72)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact alias_load hR rfl rfl (hw _ _ (by simp [OctArgs.cells]) (by omega))


/-! ## From `c10` to `c11` -/

/-- At `c11` and the cuts after it. -/
def P11 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  OctBase S a m0 d ∧ G11 a m0 g

omit [Host] in
/-- `c10`'s regions. -/
theorem c10_R [Kraken.Labels] {g : Nat → BitVec 64} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h5 : g 5 = a.env) (hG : G10 a m0 g) : c10.regions g = R10 a m0 := by
  obtain ⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩ := hG
  show [(g 17, 56), (g 5, 72), (g 18, 8), (g 19, 32), (g 20, 1384), (g 21, 8), (g 22, 16), (g 25, 8),
    (g 26, 16), (g 27, 8), (g 28, 8)] = _
  rw [h17, h5, g18, g19, g20, g21, g22, g25, g26, g27, g28]
  rfl

omit [Host] in
/-- The regions of a cut with `rs14`'s. -/
theorem rs14_R [Kraken.Labels] {B : Cut} (hB : B.rs = rs14) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env) (hG : G11 a m0 g) :
    B.regions g = R14 a m0 := by
  obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB]
  show [(g 17, 56), (g 5, 72), (g 18, 8), (g 19, 32), (g 20, 1384), (g 21, 8), (g 22, 16), (g 25, 8),
    (g 26, 16), (g 27, 8), (g 28, 8), (g 23, 8), (g 24, 8), (g 29, 48)] = _
  rw [h17, h5, g18, g19, g20, g21, g22, g25, g26, g27, g28, g23, g24, g29]
  rfl

/-- The edge from `c10` to `c11`: `sub`'s and `num_blocks`' pointers, words of `global`'s region,
and `self`, a word of the captures. -/
def σ11 : List (Nat × Sym) := [(23, .load 6 0 8), (24, .load 6 8 8), (29, .load 1 0 8)]

omit [Host] in
theorem e10 : edgeOkF 18 σ11 c10 c11 11 w10.S0 [(4, 0, 1384)] = true := by heavy_decide

omit [Host] in
theorem c10c : (c10.dirty ++ [(4, 0, 1384)]).all (covered σ11 [] c10 c11) = true := by decide

/-- **From `c10` to `c11`.** -/
theorem c10_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c10 (P10 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c11 (P11 S a m0) g st) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hb0, hG⟩ := hA.p
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans hrdi
  have hRA := c10_R h17 h5 hG
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w10 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb := base_step (lim := [(4, 0, 1384)]) hb0 rfl rfl hA.wf hm (by heavy_decide)
    fun x hx => .inr (scr_of_inLim h hS (by rw [show (c10.envAt k g st.data).regions = _ from hRA]; rfl)
      (.inl (by rw [show (c10.envAt k g st.data).regions = _ from hRA]; rfl)) (by decide) hx)
  let env := c10.envAt k g st.data
  have hw : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 16 →
      ∀ d : MachineData, OctBase S a m0 d → wordOf d.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat :=
    fun o v hv ho d hd => cell_word h hd (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  have ecell : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 16 →
      (Sym.load 6 o 8).eval env = v := fun o v hv ho => by
    show env.load 6 o 8 = v
    rw [load_eq, show env.base 6 = a.pGlobal from by rw [show env.base 6 = _ from base_of hRA 6]; rfl]
    exact ofNat_word (hw o v hv ho _ hb0)
  have hself : (Sym.load 1 0 8).eval env = a.self := by
    show env.load 1 0 8 = a.self
    rw [load_eq, show env.base 1 = a.env from by rw [show env.base 1 = _ from base_of hRA 1]; rfl]
    exact ofNat_word (cell_word h hb0 (x := (a.env, 72)) (by simp [offs]) (by omega)
      (by rw [BitVec.add_zero]; simp [OctArgs.cells]))
  have hG' : G11 a m0 (gOf σ11 env) :=
    ⟨hG, ecell 0 _ (by simp [OctArgs.cells]) (by omega), ecell 8 _ (by simp [OctArgs.cells]) (by omega),
      hself⟩
  have hR : c11.regions (gOf σ11 env) = R14 a m0 := rs14_R rfl h17 h5 hG'
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans hk
  have ho := offs_ok h
  refine .done _ ⟨_, hA.nextF (B := c11) hm hpc (k0 := 18) (σ := σ11) (p := 11) (lim := [(4, 0, 1384)])
    e10 ?_ ?_ (bnds_ok h hS (base_of hR 4) (base_of hR 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) c10c hx))
      fun hx => hx.elim) ⟨hb, hG'⟩⟩
  · have hlen : ∀ {r b n}, (c11.regions (gOf σ11 env))[r]? = some (b, n) → r < 14 := fun hb =>
      regions_lt (B := c11.toCut) hb
    have hro : ∀ r < 14, r ∈ c11.ro ↔ r ≠ 0 ∧ r ≠ 4 := by decide
    refine fresh_gen h hS hk0 (fun r b n hb => cls h hS R14_ok (fun r _ => by rw [hR]) hro
      (hlen hb) hb) (fun r r2 b n b2 n2 hr hne hb hb2 hro1 hro2 => ?_)
      (fun r b n hr hb hro1 i hi => ?_) rfl
    · have := hlen hb; rw [hro r this] at hro1; omega
    · have := hlen hb; rw [hro r this] at hro1; omega
  · intro q hq
    simp only [c11, cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hq
    have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
        wordOf st'.data.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
      cell_word h hb (x := (a.env, 72)) (by simp [offs]) ho hv
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 6 exact alias_load hR rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
    iterate 2 exact alias_load hR rfl rfl (hw _ _ (by simp [OctArgs.cells]) (by omega) _ hb)
    exact alias_load hR rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))


end

end

end ProverAsm.Commit.X64.RunLayers.Oct
