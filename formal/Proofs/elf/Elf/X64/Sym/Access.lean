module

public import Elf.X64.Sym.Basic

/-!
# Runs whose memory accesses stay in given bytes

`Kraken.Effects.AllAcc Rd Wr post`: Kraken's `Effects.All post` with the accesses that Kraken's
semantics asks for checked, every read (`require_read_access`) of bytes of `Rd` and every write
(`require_write_access`) of bytes of `Wr`; `Sym.step1Acc Rd Wr exe` is `step1 exe` with that check.
They are the runtime contracts' `AllIn` and `step1In` (`Elf.X64.Sym.WalkIn`), here without the
runtime's statement.

`AllEnv env` and `step1Env env` check against `env`'s regions: reads of bytes of its regions
(`Env.Rd`), writes of bytes of its writable regions (`Env.Wr`). The executor's soundness (`OpOk`) is
stated with them, so a block or a walk the executor runs accesses only its environment's regions
(`Sym.exec_soundE`, `Sym.run_reachesE`). `Eventually.accMono` widens the sets; `AllAcc.all` and
`Eventually.step1` forget the check.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- The byte `q` is a byte of a region of `env`. -/
def Env.Rd (env : Env) (q : BitVec 64) : Prop :=
  ∃ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) ∧
    ∃ i < n, q = b + BitVec.ofNat 64 i

/-- The byte `q` is a byte of a writable region of `env` (one not in `env.roRegions`). -/
def Env.Wr (env : Env) (q : BitVec 64) : Prop :=
  ∃ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) ∧ r ∉ env.roRegions ∧
    ∃ i < n, q = b + BitVec.ofNat 64 i

/-- The span `sp` of an access (Kraken's `require_access` span) holds only bytes of `A`. -/
def SpanOk (A : BitVec 64 → Prop) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : BitVec 64, sp.lower.val ≤ a.toNat → a.toNat < sp.upper.val → A a

/-- **Kraken's `Effects.All` with the accesses checked**: the effects reach `post`, as `All` says,
every read Kraken's semantics asks access for is of bytes of `Rd`, and every write of bytes of
`Wr`. -/
def _root_.Kraken.Effects.AllAcc (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop) :
    Effects → Prop
  | .done a => post a
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, AllAcc Rd Wr post (cont v)
  | .require_read_access sp cont => SpanOk Rd sp ∧ AllAcc Rd Wr post (cont ())
  | .require_write_access sp cont => SpanOk Wr sp ∧ AllAcc Rd Wr post (cont ())
  | .require_exec_access _ cont => AllAcc Rd Wr post (cont ())
  | _ => False

/-- `AllAcc` with the accesses in `env`'s regions: reads of bytes of its regions, writes of bytes
of its writable regions. -/
abbrev _root_.Kraken.Effects.AllEnv (env : Env) (post : MachineState → Prop) (e : Effects) :
    Prop :=
  e.AllAcc env.Rd env.Wr post

variable {Rd Wr : BitVec 64 → Prop} {post : MachineState → Prop}

/-- `AllAcc` without the check is `All`. -/
theorem _root_.Kraken.Effects.AllAcc.all {e : Effects} (h : e.AllAcc Rd Wr post) : e.All post := by
  induction e with
  | done a => exact h
  | @undefined _ _ cont ih => exact fun v => ih v (h v)
  | require_read_access sp cont ih => exact ih () h.2
  | require_write_access sp cont ih => exact ih () h.2
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

/-- `AllAcc` for larger sets. -/
theorem _root_.Kraken.Effects.AllAcc.mono {Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q)
    (hWr : ∀ q, Wr q → Wr' q) {e : Effects} (h : e.AllAcc Rd Wr post) : e.AllAcc Rd' Wr' post := by
  induction e with
  | done a => exact h
  | @undefined _ _ cont ih => exact fun v => ih v (h v)
  | require_read_access sp cont ih => exact ⟨fun a h1 h2 => hRd a (h.1 a h1 h2), ih () h.2⟩
  | require_write_access sp cont ih => exact ⟨fun a h1 h2 => hWr a (h.1 a h1 h2), ih () h.2⟩
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

/-- The span Kraken asks access for, for `bytes` bytes at `A`, holds only the bytes `A + j`,
`j < n`, `bytes` at most `n`. -/
theorem spanOk_require {R : BitVec 64 → Prop} {A : BitVec 64} {bytes : UInt64} {n : Nat}
    (hn : bytes.toNat ≤ n) (h : ∀ j < n, R (A + BitVec.ofNat 64 j))
    (acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects) (P : Effects → Prop)
    (hacc : ∀ sp k, SpanOk R sp → P (k ()) → P (acc sp k)) {ok : Unit → Effects}
    (hok : P (ok ())) : P (Kraken.require_access acc A bytes ok) := by
  have hA := A.isLt
  have hb : bytes.toNat < 2 ^ 64 := bytes.toNat_lt
  have hat (a : BitVec 64) (j : Nat) (hj : j < bytes.toNat) (he : A.toNat + j = a.toNat ∨
      A.toNat + j = a.toNat + 2 ^ 64) : R a := by
    have : A + BitVec.ofNat 64 j = a := by
      apply BitVec.eq_of_toNat_eq
      have := a.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases he with he | he
      · rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), he, Nat.mod_eq_of_lt this]
      · rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), he, Nat.add_mod_right, Nat.mod_eq_of_lt this]
    exact this ▸ h j (by omega)
  unfold Kraken.require_access
  dsimp only
  split
  · rename_i hs
    refine hacc _ _ (fun a h1 h2 => ?_) hok
    simp only [Fin.val_castSucc, BitVec.val_toFin] at h1 h2
    exact hat a (a.toNat - A.toNat) (by omega) (.inl (by omega))
  · rename_i hs
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hs
    refine hacc _ _ (fun a h1 _ => ?_) (hacc _ _ (fun a _ h2 => ?_) hok)
    · simp only [Fin.val_castSucc, BitVec.val_toFin] at h1
      exact hat a (a.toNat - A.toNat) (by have := a.isLt; omega) (.inl (by omega))
    · simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at h2
      exact hat a (a.toNat + 2 ^ 64 - A.toNat) (by omega) (.inr (by omega))

theorem toNat_ofNat_le (n : Nat) : (UInt64.ofNat n).toNat ≤ n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

/-- **A read of `n` bytes at `A`, each a byte of `Rd`**, passes the check. -/
theorem _root_.Kraken.Effects.AllAcc.read {A : BitVec 64} {n : Nat}
    (h : ∀ j < n, Rd (A + BitVec.ofNat 64 j)) {ok : Unit → Effects}
    (hok : (ok ()).AllAcc Rd Wr post) :
    (Kraken.require_access .require_read_access A (UInt64.ofNat n) ok).AllAcc Rd Wr post :=
  spanOk_require (toNat_ofNat_le n) h Kraken.Effects.require_read_access
    (fun e => e.AllAcc Rd Wr post)
    (fun _ _ hs hk => And.intro hs hk) hok

/-- **A write of `n` bytes at `A`, each a byte of `Wr`**, passes the check. -/
theorem _root_.Kraken.Effects.AllAcc.write {A : BitVec 64} {n : Nat}
    (h : ∀ j < n, Wr (A + BitVec.ofNat 64 j)) {ok : Unit → Effects}
    (hok : (ok ()).AllAcc Rd Wr post) :
    (Kraken.require_access .require_write_access A (UInt64.ofNat n) ok).AllAcc Rd Wr post :=
  spanOk_require (toNat_ofNat_le n) h Kraken.Effects.require_write_access
    (fun e => e.AllAcc Rd Wr post)
    (fun _ _ hs hk => And.intro hs hk) hok

/-- One step of the laid out program `exe`, as `step1`, reading only bytes of `Rd` and writing only
bytes of `Wr`. -/
def step1Acc (Rd Wr : BitVec 64 → Prop) (exe : Executable) (s : MachineState)
    (post : MachineState → Prop) : Prop :=
  (Executable.step exe s .done).AllAcc Rd Wr post

/-- One step of `exe` reading only bytes of `env`'s regions and writing only bytes of its writable
regions. -/
abbrev step1Env (env : Env) (exe : Executable) : MachineState → (MachineState → Prop) → Prop :=
  step1Acc env.Rd env.Wr exe

/-- A run under one step relation is a run under a weaker one. -/
theorem _root_.Eventually.of_imp {σ : Type} {R₁ R₂ : σ → (σ → Prop) → Prop}
    (himp : ∀ s P, R₁ s P → R₂ s P) {P : σ → Prop} {s : σ} (h : Eventually R₁ P s) :
    Eventually R₂ P s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hs _ ih => exact .step s mid (himp _ _ hs) ih

/-- A run to `p` is a run to any weaker `q`, under any step relation. -/
theorem _root_.Eventually.monoR {σ : Type} {R : σ → (σ → Prop) → Prop} {p q : σ → Prop} {s : σ}
    (h : Eventually R p s) (k : ∀ s', p s' → q s') : Eventually R q s :=
  eventually_weaken _ p q s k h

/-- A run whose accesses are in `Rd` and `Wr` is a run. -/
theorem _root_.Eventually.step1 {exe : Executable} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr exe) P s) : Eventually (step1 exe) P s :=
  Eventually.of_imp (fun _ _ h => Kraken.Effects.AllAcc.all h) h

/-- A run whose accesses are in `Rd` and `Wr` has them in larger sets. -/
theorem _root_.Eventually.accMono {Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q)
    (hWr : ∀ q, Wr q → Wr' q) {exe : Executable} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr exe) P s) : Eventually (step1Acc Rd' Wr' exe) P s :=
  Eventually.of_imp (fun _ _ h => Kraken.Effects.AllAcc.mono hRd hWr h) h

/-- `Rd` holds every byte of every region of `env`. -/
theorem Env.rd_sub {env : Env}
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i)) :
    ∀ q, env.Rd q → Rd q :=
  fun _ ⟨r, b, n, hb, i, hi, he⟩ => he ▸ hRd r b n hb i hi

/-- `Wr` holds every byte of every writable region of `env`. -/
theorem Env.wr_sub {env : Env}
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)) :
    ∀ q, env.Wr q → Wr q :=
  fun _ ⟨r, b, n, hb, hro, i, hi, he⟩ => he ▸ hWr r b n hb hro i hi

end

end NativeRustcX64.Sym
