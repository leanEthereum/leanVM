module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Chain

/-!
# `vertical::products_into`'s closure: the body's walks

From the entry to `q3`, five walks, each to the next cut by `kstep`, the cut's own facts by the
stage lemmas: `q1` holds `a·b`'s unreduced coefficients (`QF st1`), `p1` its limbs (`PF abG`), `q2`
those and `c·d`'s unreduced, `p2` both products' limbs, `q3` `(a·b)·(c·d)`'s unreduced.
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Bus.ProductsIntoClosure0 (code)

public section

section
variable [Host] {k Sk : Nat} {m0 : MachineData}

omit [Host] in
theorem st_ok1 : ∀ e ∈ st1, e.2.1 < 3 ∧ e.2.2.1 < 2 := by decide
omit [Host] in
theorem st_ok2 : ∀ e ∈ st2, e.2.1 < 3 ∧ e.2.2.1 < 2 := by decide
omit [Host] in
theorem st_ok3 : ∀ e ∈ st3, e.2.1 < 3 ∧ e.2.2.1 < 2 := by decide

/-- An operand's limbs, as an environment loads them. -/
theorem ld_eval {env : Env} {r : Nat} {p : BitVec 64} {v : Fin 8 → E} (hb : env.base r = p)
    (hx : ProverAsm.Bus.X64.ProductsInto.X8At env.mem0 p v) :
    ∀ h < 2, ∀ i < 4, ∀ m < 3, (ld r h i m).eval env = lwk m (at8 v (4 * h + i)) := by
  intro h hh i hi m hm
  show env.load r (96 * h + 32 * m + 8 * i) 8 = _
  refine load_of_byteOf fun t ht => ?_
  rw [hb, show 96 * h + 32 * m + 8 * i + t = 96 * h + (32 * m + (8 * i + t)) by omega,
    ProverAsm.Bus.X64.ProductsInto.X8At.byte hx hh hm hi ht, lwk_eq hm, at8, dite_eq_left_of_eq_true (eq_true (by omega))]

/-- An operand's bytes, kept outside the frame. -/
theorem x8_keep (hf : KF Sk m0) {d : MachineData} (hfr : Fr m0 d) {p : BitVec 64} (hp : (p, 192) ∈ (kregs m0).drop 1)
    {v : Fin 8 → E} (hx : ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem p v) :
    ProverAsm.Bus.X64.ProductsInto.X8At d.dmem p v := by
  obtain ⟨hnw, hap, -, -⟩ := hf.buf _ hp
  have := hf.sk; have := hf.le; have := hf.top
  intro i hi
  rw [ProverAsm.Bus.X64.ProductsInto.x8Bytes_length] at hi
  rw [hfr.1 _ fun h => ?_]
  · exact hx i (by rw [ProverAsm.Bus.X64.ProductsInto.x8Bytes_length]; exact hi)
  · have h1 := rsp_sub_toNat (m0 := m0) (n := 392) (by omega)
    have h' : (p + BitVec.ofNat 64 i - fb m0).toNat < 392 := h
    rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by dsimp only at hnw; omega), h1] at h'
    dsimp only at hap hnw
    have := p.isLt
    omega


/-- A cut's region `r`'s base, from the entry's regions. -/
theorem base_of {c : Cut2} (hrs : c.rs = entry.rs) {g : Nat → BitVec 64} (hg : ∀ j < 19, g j = g0 m0 j)
    {d : MachineData} {r : Nat} {q : BitVec 64 × Nat} (hq : (kregs m0)[r]? = some q) :
    (c.envAt k g d).base r = q.1 :=
  Env.base_eq (n := q.2) (by rw [regions_of hrs hg]; exact hq)

omit [Host] in
theorem at8_mul (X Y : Fin 8 → E) {n : Nat} (hn : n < 8) :
    at8 (fun p => X p * Y p) n = pr X Y n := by
  simp [at8, pr, hn]

omit [Host] in
theorem stOk1 : stOk abG st1 = true := by decide
omit [Host] in
theorem stOk2 : stOk cdG st2 = true := by decide

omit [Host] in
theorem keep_lookup {σ : List (Nat × Sym)} (hk : (List.range 24).all (fun j => σ.lookup (20 + j) == some (.var (20 + j))) = true)
    {env : Env} {j : Nat} (h1 : 20 ≤ j) (h2 : j < 44) [Kraken.Labels] : gOf σ env j = env.vars j := by
  have := List.all_eq_true.mp hk (j - 20) (List.mem_range.mpr (by omega))
  rw [show 20 + (j - 20) = j by omega, beq_iff_eq] at this
  rw [gOf_lookup this]
  rfl

omit [Host] in
theorem abG_range {h m i : Nat} (hh : h < 2) (hm : m < 3) (hi : i < 4) : 20 ≤ abG h m + i ∧ abG h m + i < 44 := by
  unfold abG; omega

/-- **`a·b`'s products** (`wE`). -/
theorem kw1 (hp : Placed code k) (hf : KF Sk m0) {a b : Fin 8 → E}
    (ha : ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem (reg m0 .rsi) a)
    (hb : ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem (reg m0 .rdx) b) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 392 (fun _ => False) kH entry (KP m0 fun _ => True) g st)
    (hd : st.data = m0) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 392 (fun _ => False) kH q1 (KP m0 (QF st1 a b)) g' st') st := by
  have hg := hA.p.1
  refine At2.walk hp hA wE (by simp [AllOf, Stop.RetOk]) ⟨fun st' hl =>
    .done _ ⟨_, kstep (A := entry) (B := q1) hf rfl rfl (dirty_ok _ (by simp)) rfl rfl rfl hA hl.1 hl.2.2 okEQ1 keysE fun _ => ?_⟩, trivial⟩
  have hmem : (entry.envAt k g st.data).mem0 = m0.dmem := by rw [← hd]; rfl
  refine q_val st_ok1 (ld_eval (r := 2) (base_of rfl hg (q := (reg m0 .rsi, 192)) rfl) (by rw [hmem]; exact ha))
    (ld_eval (r := 3) (base_of rfl hg (q := (reg m0 .rdx, 192)) rfl) (by rw [hmem]; exact hb))
    prodQ1 fun j T h => gOf_lookup h

/-- **`a·b` reduced** (`wQ1`). -/
theorem kw2 (hp : Placed code k) (hf : KF Sk m0) {a b : Fin 8 → E} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 392 (fun _ => False) kH q1 (KP m0 (QF st1 a b)) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 392 (fun _ => False) kH p1 (KP m0 (PF abG a b)) g' st') st := by
  refine At2.walk hp hA wQ1 (by simp [AllOf, Stop.RetOk]) ⟨fun st' hl =>
    .done _ ⟨_, kstep (A := q1) (B := p1) hf rfl rfl (dirty_ok _ (by simp)) rfl rfl rfl hA hl.1 hl.2.2 okQ1P1 keysQ1 fun hq => ?_⟩, trivial⟩
  intro h hh m hm i hi
  obtain ⟨e, he, h1, h2, h3⟩ := stOk_mem stOk1 hh hm
  obtain ⟨T, hT, hv⟩ := p_val hq (envQ := q1.envAt k g st.data) rfl redP1 he hi
  rw [h1, h2, h3] at *
  rw [gOf_lookup hT, hv]

/-- **`c·d`'s products** (`wP1`), `a·b` carried. -/
theorem kw3 (hp : Placed code k) (hf : KF Sk m0) {a b c d : Fin 8 → E}
    (hc : ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem (reg m0 .rcx) c)
    (hd : ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem (reg m0 .r8) d) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 392 (fun _ => False) kH p1 (KP m0 (PF abG a b)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 392 (fun _ => False) kH q2
      (KP m0 fun g => PF abG a b g ∧ QF st2 c d g) g' st') st := by
  obtain ⟨hg, hfr, -⟩ := hA.p
  refine At2.walk hp hA wP1 (by simp [AllOf, Stop.RetOk]) ⟨fun st' hl =>
    .done _ ⟨_, kstep (A := p1) (B := q2) hf rfl rfl (dirty_ok _ (by simp)) rfl rfl rfl hA hl.1 hl.2.2 okP1Q2 keysP1 (fun hab => ⟨?_, ?_⟩)⟩, trivial⟩
  · intro h hh m hm i hi
    obtain ⟨r1, r2⟩ := abG_range hh hm hi
    rw [keep_lookup keepP1 r1 r2]
    exact hab h hh m hm i hi
  · refine q_val st_ok2 (ld_eval (r := 4) (base_of rfl hg (q := (reg m0 .rcx, 192)) rfl)
      (x8_keep hf hfr (by simp [kregs]) hc))
      (ld_eval (r := 5) (base_of rfl hg (q := (reg m0 .r8, 192)) rfl) (x8_keep hf hfr (by simp [kregs]) hd))
      prodQ2 fun j T h => gOf_lookup h

/-- **`c·d` reduced** (`wQ2`), `a·b` carried. -/
theorem kw4 (hp : Placed code k) (hf : KF Sk m0) {a b c d : Fin 8 → E} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 392 (fun _ => False) kH q2
      (KP m0 fun g => PF abG a b g ∧ QF st2 c d g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 392 (fun _ => False) kH p2
      (KP m0 fun g => PF abG a b g ∧ PF cdG c d g) g' st') st := by
  refine At2.walk hp hA wQ2 (by simp [AllOf, Stop.RetOk]) ⟨fun st' hl =>
    .done _ ⟨_, kstep (A := q2) (B := p2) hf rfl rfl (dirty_ok _ (by simp)) rfl rfl rfl hA hl.1 hl.2.2 okQ2P2 keysQ2 (fun ⟨hab, hq⟩ => ⟨?_, ?_⟩)⟩,
    trivial⟩
  · intro h hh m hm i hi
    obtain ⟨r1, r2⟩ := abG_range hh hm hi
    rw [keep_lookup keepQ2 r1 r2]
    exact hab h hh m hm i hi
  · intro h hh m hm i hi
    obtain ⟨e, he, h1, h2, h3⟩ := stOk_mem stOk2 hh hm
    obtain ⟨T, hT, hv⟩ := p_val hq (envQ := q2.envAt k g st.data) rfl redP2 he hi
    rw [h1, h2, h3] at *
    rw [gOf_lookup hT, hv]

/-- **`(a·b)·(c·d)`'s products** (`wP2`). -/
theorem kw5 (hp : Placed code k) (hf : KF Sk m0) {a b c d : Fin 8 → E} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 392 (fun _ => False) kH p2
      (KP m0 fun g => PF abG a b g ∧ PF cdG c d g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 392 (fun _ => False) kH q3
      (KP m0 (QF st3 (fun p => a p * b p) (fun p => c p * d p))) g' st') st := by
  refine At2.walk hp hA wP2 (by simp [AllOf, Stop.RetOk]) ⟨fun st' hl =>
    .done _ ⟨_, kstep (A := p2) (B := q3) hf rfl rfl (dirty_ok _ (by simp)) rfl rfl rfl hA hl.1 hl.2.2 okP2Q3 keysP2 (fun ⟨hab, hcd⟩ => ?_)⟩, trivial⟩
  refine q_val st_ok3 (envA := p2.envAt k g st.data) (fun h hh i hi m hm => ?_)
    (fun h hh i hi m hm => ?_) prodQ3 fun j T h => gOf_lookup h
  · show g (abG h m + i) = _
    rw [hab h hh m hm i hi, at8_mul _ _ (by omega)]
  · show g (cdG h m + i) = _
    rw [hcd h hh m hm i hi, at8_mul _ _ (by omega)]

end

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
