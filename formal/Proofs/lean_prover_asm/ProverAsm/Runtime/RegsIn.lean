module

public import ProverAsm.Runtime.TaskRegions
public import ProverAsm.Runtime.ClaimIn
public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.Cfg.AccRo

/-!
# The regions of a confined walk

- `regions_confinedR`, `regions_apartR`: jobs of tasks on disjoint regions (`TaskRegions`) with the bytes `R` that the claims' code reads
  beside their regions;
- `EnvIn`, `RegsIn`: a walk's environment within the bytes that it may read and write, region by region;
- `frame_scratchRet`: a frame's bytes, with the return address, are in the claim's stack.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-! ## Tasks on disjoint regions that read shared bytes -/

section
variable {f : Nat → DataMem → DataMem} {Reg : Nat → BitVec 64 → Prop} {n : Nat} {cell : BitVec 64}
  {R : Claim → BitVec 64 → Prop}

/-- **The claims are confined to their tasks' regions and the bytes `R`**, none of them the word at `cell`. -/
theorem regions_confinedR (h : TaskRegions f Reg n cell)
    (hcell : ∀ c, ∀ i < 8, ¬ R c (cell + BitVec.ofNat 64 i)) :
    Confined (regionsEff f n) (regionsW Reg n) R cell :=
  have h0 := regions_confined h
  ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (.inr (hp.resolve_left id)),
    fun c i hi ↦ ⟨(h0.2.2 c i hi).1, hcell c i hi⟩⟩

/-- **Claims on ranges apart share no byte that one of them writes**: their tasks' regions are disjoint, and none of the
bytes `R` that a claim reads is in a task's region. -/
theorem regions_apartR (h : TaskRegions f Reg n cell) (hR : ∀ c, ∀ t < n, ∀ p, Reg t p → ¬ R c p) {c c' : Claim}
    (hc : RangesApart c c') (p : BitVec 64) (hw : regionsW Reg n c p) : ¬ regionsW Reg n c' p ∧ ¬ R c' p := by
  obtain ⟨t, h1, h2, ht, hr⟩ := hw
  refine ⟨?_, hR c' t ht p hr⟩
  rintro ⟨t', h1', h2', ht', hr'⟩
  have htt : t ≠ t' := by rcases hc with hc | hc <;> omega
  exact h.disjoint t t' ht ht' htt p hr hr'

end

/-! ## A walk's regions within `Rd` and `Wr` -/

/-- **A walk's `hRd`**: each byte of each region is one of `P`. -/
theorem regions_rd {l : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (h : ∀ y ∈ l, ∀ i < y.2, P (y.1 + BitVec.ofNat 64 i)) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), l[r]? = some (b, n) → ∀ i < n, P (b + BitVec.ofNat 64 i) :=
  fun _ b n hr ↦ h (b, n) (List.mem_of_getElem? hr)

/-- **A walk's `hWr`**: its first `k` regions are read-only, and each byte of each other region is one of `P`. -/
theorem regions_wr {l : List (BitVec 64 × Nat)} {ro : List Nat} {P : BitVec 64 → Prop} (k : Nat)
    (hro : ∀ r < k, r ∈ ro) (h : ∀ y ∈ l.drop k, ∀ i < y.2, P (y.1 + BitVec.ofNat 64 i)) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), l[r]? = some (b, n) → r ∉ ro → ∀ i < n,
      P (b + BitVec.ofNat 64 i) := by
  intro r b n hr hn
  have hk : k ≤ r := Nat.le_of_not_lt fun h' ↦ hn (hro r h')
  have hd : (l.drop k)[r - k]? = some (b, n) := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hk]
    exact hr
  exact h (b, n) (List.mem_of_getElem? hd)

/-! ## Blocks within `Rd` and `Wr` -/

section
variable {Rd Wr : BitVec 64 → Prop}

/-- **An environment's regions are within `Rd`**, its writable ones within `Wr`. -/
@[expose] def EnvIn (Rd Wr : BitVec 64 → Prop) (env : Env) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
    Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → Wr (b + BitVec.ofNat 64 i))

/-- The regions `l`, the first of index `k`, are within `Rd`, those not in `ro` within `Wr`. -/
@[expose] def RegsIn (Rd Wr : BitVec 64 → Prop) (ro : List Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | k, y :: l => (∀ i < y.2, Rd (y.1 + BitVec.ofNat 64 i) ∧ (k ∉ ro → Wr (y.1 + BitVec.ofNat 64 i))) ∧
      RegsIn Rd Wr ro (k + 1) l

theorem RegsIn.get {ro : List Nat} : ∀ {k : Nat} {l : List (BitVec 64 × Nat)}, RegsIn Rd Wr ro k l →
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), l[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i) ∧ (k + r ∉ ro → Wr (b + BitVec.ofNat 64 i))
  | _, [], _, r, b, n, hr, _, _ => by simp at hr
  | k, y :: l, h, 0, b, n, hr, i, hi => by
    obtain rfl : y = (b, n) := by simpa using hr
    exact h.1 i hi
  | k, y :: l, h, r + 1, b, n, hr, i, hi => by
    have := h.2.get r b n (by simpa using hr) i hi
    rwa [Nat.add_assoc, Nat.add_comm 1 r] at this

/-- The environment's regions one by one. -/
theorem EnvIn.of {env : Env} (h : RegsIn Rd Wr env.roRegions 0 env.regions) : EnvIn Rd Wr env := fun r b n hr i hi ↦ by
  have := h.get r b n hr i hi
  rwa [Nat.zero_add] at this

/-- A read-only region within `Rd`. -/
theorem roIn {ro : List Nat} {k n : Nat} {b : BitVec 64} (hk : k ∈ ro) (h : ∀ i < n, Rd (b + BitVec.ofNat 64 i)) :
    ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ (k ∉ ro → Wr (b + BitVec.ofNat 64 i)) :=
  fun i hi ↦ ⟨h i hi, fun hn ↦ absurd hk hn⟩

/-- A region within `Rd` and `Wr`. -/
theorem rwIn {ro : List Nat} {k n : Nat} {b : BitVec 64}
    (h : ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i)) :
    ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ (k ∉ ro → Wr (b + BitVec.ofNat 64 i)) :=
  fun i hi ↦ ⟨(h i hi).1, fun _ ↦ (h i hi).2⟩

/-- `exec_atAcc` with the environment's regions as one hypothesis. -/
theorem exec_atIn [Host] {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hin : EnvIn Rd Wr env) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  exec_atAcc hk hx hwf hret hpc hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    (fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) cont

/-- `walk_thenAcc` with the environment's regions as one hypothesis. -/
theorem walk_thenIn [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hin : EnvIn Rd Wr env) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually (step1Acc Rd Wr Host.exe) R st') lv) :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_thenAcc hp hw hwf hret (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    (fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) hpc hm cont

/-- `walk_casesAcc` with the environment's regions as one hypothesis. -/
theorem walk_casesIn [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hin : EnvIn Rd Wr env) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_casesAcc hp hw hwf hret (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    (fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) hpc hm cont

end

/-- The bytes of `w` consecutive words. -/
theorem bytes_words {P : BitVec 64 → Prop} {a : BitVec 64} {w : Nat}
    (h : ∀ j < w, ∀ i < 8, P (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i)) :
    ∀ i < 8 * w, P (a + BitVec.ofNat 64 i) := fun i hi ↦ by
  have := h (i / 8) (by omega) (i % 8) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- **A frame's bytes are the claim's stack's**: the first `n` bytes from `F` below RSP, the return address's at most. -/
theorem frame_scratchRet {m : MachineData} {S F n : Nat} (hst : StackOk m S) (hF : F ≤ S) (hn : n ≤ F + 8) :
    ∀ i < n, scratchRet m S (rspOf m - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := by
  intro i hi
  have h1 := hst.1
  have := (rspOf m).isLt
  unfold scratchRet InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

end ProverAsm.Runtime
