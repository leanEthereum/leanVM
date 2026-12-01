module

public import X86.Cfg.SpecWMono
public import X86.Sym.Sound
public import X86.Sym.Facts
public import X86.Cfg.TsoState

/-!
# The symbolic executor records every store an instruction names

`Conc.instrStores` lists the bytes an instruction names as stored to, from its syntax. Where the executor steps an
instruction (`stepD`), every one of those bytes is covered by a write of the state after it (`stepD_cov`): every
store goes through `SState.storeAt` (`storeAt_cov`), at the address operand Kraken computes (`Match.addr`). So a
walk whose leaves' writes lie in `W` names stores only in `W` (`ConcLiftSWalk`), which a confinement of value
changes (`SpecW`) does not say for a store of a byte's own value.
-/

namespace X86.Sym

open X86.Conc

@[expose] public section

variable [XHostV] {env : Env} {S S' : SState} {m : MachineData}

/-- `S`'s writes cover the `n` bytes at `A`. -/
def Covers (env : Env) (S : SState) (A : BitVec 64) (n : Nat) : Prop := ∀ p, InRange A n p → Written env S p

omit [XHostV] in
theorem Covers.of_le {A : BitVec 64} {n : Nat} (h : Covers env S A n) (hle : MemLe S.mem S'.mem) :
    Covers env S' A n := fun p hp ↦ (h p hp).of_le hle

omit [XHostV] in
/-- A range of `k + n` bytes is its first `k` and the `n` after them. -/
theorem inRange_split {A p : BitVec 64} {k n : Nat} (hk : k < 2 ^ 64) (h : InRange A (k + n) p) :
    InRange A k p ∨ InRange (A + BitVec.ofNat 64 k) n p := by
  unfold InRange at *
  by_cases hlt : (p - A).toNat < k
  · exact .inl hlt
  · right
    have e : p - (A + BitVec.ofNat 64 k) = (p - A) - BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    have := (p - A).isLt
    omega

/-- **A symbolic store covers the bytes it stores.** -/
theorem storeAt_cov (hm : Match env S m) (hwf : env.WF) {a u : Sym} {n : Nat} (h : S.storeAt a n u = some S') :
    Covers env S' (a.eval env) n := by
  intro p hp
  have hn : 0 < n := by unfold InRange at hp; omega
  unfold SState.storeAt at h
  cases hacc : S.access a n with
  | some ro =>
    obtain ⟨r, o⟩ := ro
    rw [hacc] at h
    cases h
    obtain ⟨b, sz, hb, hle, ha⟩ := hm.access hacc
    have hnw := hwf.noWrap r b sz hb
    rw [ha] at hp
    have hbo : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat b o (by omega)
    rw [inRange_iff (by omega), hbo] at hp
    exact ⟨⟨r, o, n, u⟩, List.mem_cons_self, b, sz, hb, show b.toNat + o ≤ p.toNat by omega,
      show p.toNat < b.toNat + o + n by omega⟩
  | none =>
    rw [hacc] at h
    cases hs : S.slots a n with
    | none => rw [hs] at h; cases h
    | some q =>
      obtain ⟨r, o, x, s, B⟩ := q
      rw [hs] at h
      cases h
      obtain ⟨b, sz, hb, hns, hn0, hle, hX, ha⟩ := hm.slots hwf hs
      have hnw := hwf.noWrap r b sz hb
      have hsX : s * (x.eval env).toNat ≤ s * (B - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [ha] at hp
      have hbo : (b + BitVec.ofNat 64 (o + s * (x.eval env).toNat)).toNat = b.toNat + (o + s * (x.eval env).toNat) :=
        toNat_add_ofNat b _ (by omega)
      rw [inRange_iff (by omega), hbo] at hp
      refine ⟨slotWrite S.mem r o s n x u (x.eval env).toNat, List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.mem_range.mpr hX, rfl⟩), b, sz, hb,
        show b.toNat + (o + s * (x.eval env).toNat) ≤ p.toNat by omega,
        show p.toNat < b.toNat + (o + s * (x.eval env).toNat) + n by omega⟩

/-- A state that agrees with `m`'s registers. -/
abbrev RegsAt (env : Env) (S : SState) (m : MachineData) : Prop := ∃ m0 : MachineData, Match env S m0 ∧ m0.regs = m.regs

theorem Match.regsAt (hm : Match env S m) : RegsAt env S m := ⟨m, hm, rfl⟩

/-- A known flag's value, `false` where unknown. -/
def flagEv (env : Env) : Option SBool → Bool
  | some b => b.eval env
  | none => false

theorem Match.regsAt_flags (hm : Match env S m) (f : SFlags) : RegsAt env (S.setFlags f) m :=
  ⟨_, hm.setFlags f (st := ⟨flagEv env f.cf, false, false, flagEv env f.zf, flagEv env f.sf, flagEv env f.of⟩)
    ⟨fun b h ↦ by show flagEv env f.cf = _; rw [h]; rfl, fun b h ↦ by show flagEv env f.zf = _; rw [h]; rfl,
      fun b h ↦ by show flagEv env f.sf = _; rw [h]; rfl, fun b h ↦ by show flagEv env f.of = _; rw [h]; rfl⟩, rfl⟩

/-- **A store to a memory destination covers its bytes**, at the address Kraken computes from `m`'s registers. -/
theorem writeDst_cov (h0 : RegsAt env S m) (hwf : env.WF) {w : Width} {a : AddrExpr} {u : Sym}
    (h : S.writeDst (.mem a : Dst w) u = some S') (q : Std.Rco Int64) :
    Covers env S' (memAddr .W64 a m.regs q) w.bytes := by
  obtain ⟨m0, hm, hr⟩ := h0
  simp only [SState.writeDst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hs⟩ := h
  unfold memAddr
  rw [← hr, hm.addr hx q]
  exact storeAt_cov hm hwf hs

/-- An 8-byte symbolic store keeps a state matching some machine. -/
theorem Match.storeAt8 (hm : Match env S m) (hwf : env.WF) {a u : Sym} (h : S.storeAt a 8 u = some S') :
    ∃ m1 : MachineData, Match env S' m1 :=
  ⟨_, (hm.storeAt hwf h (by decide) (Nat.le_refl _) _ (store_bytes .W64 (u.eval env))).2⟩

omit [XHostV] in
theorem covers_join {A : BitVec 64} {k n : Nat} (hk : k < 2 ^ 64) (h1 : Covers env S A k)
    (h2 : Covers env S (A + BitVec.ofNat 64 k) n) : Covers env S A (k + n) :=
  fun p hp ↦ (inRange_split hk hp).elim (h1 p) (h2 p)

theorem eval_mkAdd64_lit (a : Sym) (k : Nat) : (mkAdd64 a (.lit k)).eval env = a.eval env + BitVec.ofNat 64 k := by
  rw [eval_mkAdd64]
  rfl

/-- **A vector store covers its bytes.** -/
theorem vstore_cov (hm : Match env S m) (hwf : env.WF) {a : Sym} {v : VSym} {w : AvxWidth}
    (h : S.vstore a v w = some S') : Covers env S' (a.eval env) w.bytes := by
  unfold SState.vstore at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, h2⟩ := h
    obtain ⟨m1, hm1⟩ := hm.storeAt8 hwf h1
    have c1 := (storeAt_cov hm hwf h1).of_le (storeAt_grows (MemLe.refl _) _ _ _ _ h2)
    have c2 := storeAt_cov hm1 hwf h2
    rw [eval_mkAdd64_lit] at c2
    exact covers_join (k := 8) (n := 8) (by decide) c1 c2
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, S2, h2, S3, h3, h4⟩ := h
    obtain ⟨m1, hm1⟩ := hm.storeAt8 hwf h1
    obtain ⟨m2, hm2⟩ := hm1.storeAt8 hwf h2
    obtain ⟨m3, hm3⟩ := hm2.storeAt8 hwf h3
    have l4 : MemLe S3.mem S'.mem := storeAt_grows (MemLe.refl _) _ _ _ _ h4
    have g2 : MemLe S2.mem S'.mem := (storeAt_grows (MemLe.refl _) _ _ _ _ h3).trans l4
    have g1 : MemLe S1.mem S'.mem := (storeAt_grows (MemLe.refl _) _ _ _ _ h2).trans g2
    have c1 := (storeAt_cov hm hwf h1).of_le g1
    have c2 := (storeAt_cov hm1 hwf h2).of_le g2
    have c3 := (storeAt_cov hm2 hwf h3).of_le l4
    have c4 := storeAt_cov hm3 hwf h4
    rw [eval_mkAdd64_lit] at c2
    rw [eval_mkAdd64_lit] at c3
    rw [eval_mkAdd64_lit] at c4
    have c12 := covers_join (k := 8) (n := 8) (by decide) c1 c2
    have c123 := covers_join (k := 16) (n := 8) (by decide) c12 c3
    exact covers_join (k := 24) (n := 8) (by decide) c123 c4
  · cases h

end

end X86.Sym
