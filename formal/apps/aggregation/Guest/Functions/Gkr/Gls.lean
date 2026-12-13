/-
  Guest.Functions.Gkr.Gls

  `gkr_layers__L{o}`, its loop and `gkr_last_layers__L{r}_L{o}`, soundly: they call every layer
  `j < 4n + r`, each a step of two levels.
-/

module

public import Guest.Functions.Gkr.GlLayerS
import Guest.Functions.Common.Vc
import Guest.Functions.Common.Find
import Guest.Functions.Tables.Basic
import Guest.Vc
import Guest.ValRef
import Guest.Value.Bits
import Guest.Value.FieldBits
import Common.KernelRfl
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The radix-four layers' dispatch, soundly

`gkr_layers(layers, rounds, gkr_pts, n_four, rem_g, start_g, g_bus_mu, tabs, stream, odd)`
(`guests/lean_ethereum.py`) at `n_four = g^n`, `rem_g = g^r`: its loop calls the layers `4m + p`,
`m < n`, `p < 4`, at `x_m = g^m`, `x_j = x_m^4·g^p`, and `gkr_last_layers__L{r}_L{o}` the layers
`4n + p`, `p < r`, at `x_m = g^n`, `x_j = g^(4n)·g^p`. `vc` computes each body's condition
(`GlsV`, `GlsIterV`, and `LsCalls`, a run of layer calls), which the kernel compares with it.

* `gls_calls`: every layer `j < 4n + r` is called;
* `gls_lyB`: so every layer `j < 4n + r` is a step of two levels (`LyB`, `gl_layer`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile

@[expose] public section

/-- `gkr_layers__L{o}`. -/
def glsName : ℕ → FnId
  | 0 => fn_idx% «gkr_layers__L0»
  | _ => fn_idx% «gkr_layers__L1»

/-- `gkr_layers__L{o}`'s loop. -/
def glsLoopName : ℕ → FnId
  | 0 => fn_idx% «gkr_layers__L0_loop0»
  | _ => fn_idx% «gkr_layers__L1_loop0»

/-- `gkr_last_layers__L{r}_L{o}`. -/
def glsLastName : ℕ → ℕ → FnId
  | 0, 0 => fn_idx% «gkr_last_layers__L0_L0»
  | 1, 0 => fn_idx% «gkr_last_layers__L1_L0»
  | 2, 0 => fn_idx% «gkr_last_layers__L2_L0»
  | 3, 0 => fn_idx% «gkr_last_layers__L3_L0»
  | 0, _ => fn_idx% «gkr_last_layers__L0_L1»
  | 1, _ => fn_idx% «gkr_last_layers__L1_L1»
  | 2, _ => fn_idx% «gkr_last_layers__L2_L1»
  | _, _ => fn_idx% «gkr_last_layers__L3_L1»

/-- `r` layer calls (through `R`) at `x_m = xm`, layer `p` on: the first at `x_j = x`, each next
at `x_j·g`; then `P`. -/
def LsCalls (R : FnId → List E → List E → Prop) (o : ℕ) (layers rounds pts xm start gmu tabs stream : E)
    (P : Prop) : ℕ → ℕ → E → Prop
  | _, 0, _ => P
  | p, r + 1, x => R (glLayerName p o) [layers, rounds, pts, xm, x, start, gmu, tabs, stream] [] ∧
      LsCalls R o layers rounds pts xm start gmu tabs stream P (p + 1) r (x * gen)

/-- `gkr_layers__L{o}`'s condition, as `vc` computes it. -/
def GlsV (rd : Reader) (o : ℕ) (layers rounds pts n4 rem start gmu tabs stream : E)
    (rets : List E) : Prop :=
  IsInK (1 + n4) ∧
    (1 + n4 ≠ 0 →
      coreProgram.Rel rd (glsLoopName o) [1, n4, layers, rounds, pts, start, gmu, tabs, stream] []) ∧
    ∃ x14, (∃ j, rem = ofK (addressOfIndex j) ∧ ∃ (_ : j < 4),
      coreProgram.Rel rd [glsLastName 0 o, glsLastName 1 o, glsLastName 2 o, glsLastName 3 o][j]
        [layers, rounds, pts, n4, n4 * n4 * (n4 * n4), start, gmu, tabs, stream] [x14]) ∧
      [0] = rets

/-- An iteration of `gkr_layers__L{o}`'s loop at depth `d + 1`, as `vc` computes it. -/
def GlsIterV (rd : Reader) (d o : ℕ) (y n4 layers rounds pts start gmu tabs stream : E) : Prop :=
  LsCalls (coreProgram.relN rd d) o layers rounds pts y start gmu tabs stream
    (IsInK (y * gen + n4) ∧ (y * gen + n4 ≠ 0 → coreProgram.relN rd d (glsLoopName o)
      [y * gen, n4, layers, rounds, pts, start, gmu, tabs, stream] []) ∧ True) 0 4 (y * y * (y * y))

private theorem gls_iff0 (rd : Reader) (layers rounds pts n4 rem start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_layers__L0» [layers, rounds, pts, n4, rem, start, gmu, tabs, stream] rets ↔
      GlsV rd 0 layers rounds pts n4 rem start gmu tabs stream rets := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layers__L0») (f := fn% «gkr_layers__L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem gls_iff1 (rd : Reader) (layers rounds pts n4 rem start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_layers__L1» [layers, rounds, pts, n4, rem, start, gmu, tabs, stream] rets ↔
      GlsV rd 1 layers rounds pts n4 rem start gmu tabs stream rets := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layers__L1») (f := fn% «gkr_layers__L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLoop_iff0 (rd : Reader) (d : ℕ) (y n4 layers rounds pts start gmu tabs stream : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layers__L0_loop0» [y, n4, layers, rounds, pts, start, gmu, tabs, stream] [] ↔
      GlsIterV rd d 0 y n4 layers rounds pts start gmu tabs stream := by
  rw [Functions.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layers__L0_loop0») (f := fn% «gkr_layers__L0_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLoop_iff1 (rd : Reader) (d : ℕ) (y n4 layers rounds pts start gmu tabs stream : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layers__L1_loop0» [y, n4, layers, rounds, pts, start, gmu, tabs, stream] [] ↔
      GlsIterV rd d 1 y n4 layers rounds pts start gmu tabs stream := by
  rw [Functions.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layers__L1_loop0») (f := fn% «gkr_layers__L1_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff00 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L0_L0» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 0 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 0 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L0_L0») (f := fn% «gkr_last_layers__L0_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff10 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L1_L0» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 0 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 1 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L1_L0») (f := fn% «gkr_last_layers__L1_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff20 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L2_L0» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 0 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 2 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L2_L0») (f := fn% «gkr_last_layers__L2_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff30 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L3_L0» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 0 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 3 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L3_L0») (f := fn% «gkr_last_layers__L3_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff01 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L0_L1» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 1 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 0 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L0_L1») (f := fn% «gkr_last_layers__L0_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff11 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L1_L1» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 1 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 1 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L1_L1») (f := fn% «gkr_last_layers__L1_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff21 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L2_L1» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 1 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 2 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L2_L1») (f := fn% «gkr_last_layers__L2_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glsLast_iff31 (rd : Reader) (layers rounds pts n4 m4 start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd fn_idx% «gkr_last_layers__L3_L1» [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) 1 layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 3 m4 := by
  rw [Functions.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_last_layers__L3_L1») (f := fn% «gkr_last_layers__L3_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

/-- **`gkr_layers__L{o}`'s call is its condition.** -/
theorem gls_iff (o : ℕ) (ho : o < 2) (rd : Reader) (layers rounds pts n4 rem start gmu tabs stream : E)
    (rets : List E) :
    coreProgram.Rel rd (glsName o) [layers, rounds, pts, n4, rem, start, gmu, tabs, stream] rets ↔
      GlsV rd o layers rounds pts n4 rem start gmu tabs stream rets :=
  match o, ho with
  | 0, _ => gls_iff0 rd layers rounds pts n4 rem start gmu tabs stream rets
  | 1, _ => gls_iff1 rd layers rounds pts n4 rem start gmu tabs stream rets

/-- **An iteration of `gkr_layers__L{o}`'s loop is its condition.** -/
theorem glsLoop_iff (o : ℕ) (ho : o < 2) (rd : Reader) (d : ℕ)
    (y n4 layers rounds pts start gmu tabs stream : E) :
    coreProgram.relN rd (d + 1) (glsLoopName o) [y, n4, layers, rounds, pts, start, gmu, tabs, stream] [] ↔
      GlsIterV rd d o y n4 layers rounds pts start gmu tabs stream :=
  match o, ho with
  | 0, _ => glsLoop_iff0 rd d y n4 layers rounds pts start gmu tabs stream
  | 1, _ => glsLoop_iff1 rd d y n4 layers rounds pts start gmu tabs stream

/-- **`gkr_last_layers__L{r}_L{o}`'s call is its condition.** -/
theorem glsLast_iff (r o : ℕ) (hr : r < 4) (ho : o < 2) (rd : Reader)
    (layers rounds pts n4 m4 start gmu tabs stream : E) (rets : List E) :
    coreProgram.Rel rd (glsLastName r o) [layers, rounds, pts, n4, m4, start, gmu, tabs, stream] rets ↔
      LsCalls (coreProgram.Rel rd) o layers rounds pts n4 start gmu tabs stream ([0] = rets) 0 r m4 :=
  match r, o, hr, ho with
  | 0, 0, _, _ => glsLast_iff00 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 1, 0, _, _ => glsLast_iff10 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 2, 0, _, _ => glsLast_iff20 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 3, 0, _, _ => glsLast_iff30 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 0, 1, _, _ => glsLast_iff01 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 1, 1, _, _ => glsLast_iff11 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 2, 1, _, _ => glsLast_iff21 rd layers rounds pts n4 m4 start gmu tabs stream rets
  | 3, 1, _, _ => glsLast_iff31 rd layers rounds pts n4 m4 start gmu tabs stream rets

/-! ## Soundness -/

/-- **A run of layer calls**: layer `p + q` at `x_j = x·g^q`, `q < r`, and `P`. -/
theorem lsCalls_sound {R : FnId → List E → List E → Prop} {o : ℕ}
    {layers rounds pts xm start gmu tabs stream : E} {P : Prop} :
    ∀ {r p : ℕ} {x : E}, LsCalls R o layers rounds pts xm start gmu tabs stream P p r x →
      (∀ q < r, R (glLayerName (p + q) o)
        [layers, rounds, pts, xm, x * gen ^ q, start, gmu, tabs, stream] []) ∧ P
  | 0, _, _, h => ⟨fun _ h => absurd h (Nat.not_lt_zero _), h⟩
  | r + 1, p, x, ⟨h1, h2⟩ => by
    obtain ⟨ih1, ih2⟩ := lsCalls_sound h2
    refine ⟨fun q hq => ?_, ih2⟩
    rcases q with _ | q
    · simpa using h1
    · have := ih1 q (by omega)
      rwa [show p + 1 + q = p + (q + 1) by omega, mul_assoc, ← pow_succ'] at this

/-- **`gkr_layers__L{o}`, soundly**: at `n_four = g^n`, `rem_g = g^r`, every layer `j < 4n + r`
is called, at `x_m = g^(j / 4)`, `x_j = g^j`. -/
theorem gls_calls {o n r : ℕ} (ho : o < 2) (hr : r < 4) (hn : n < 2 ^ 30) {rd : Reader}
    {layers rounds pts start gmu tabs stream : E} {rets : List E}
    (h : coreProgram.Rel rd (glsName o) [layers, rounds, pts, gen ^ n, gen ^ r, start, gmu, tabs,
      stream] rets) :
    ∀ j < 4 * n + r, coreProgram.Rel rd (glLayerName (j % 4) o)
      [layers, rounds, pts, gen ^ (j / 4), gen ^ j, start, gmu, tabs, stream] [] := by
  rw [gls_iff o ho] at h
  obtain ⟨-, hloop, x14, ⟨jj, hjj, hjlt, hlast⟩, -⟩ := h
  rw [← gen_pow_eq_ofK] at hjj
  obtain rfl : r = jj := gen_pow_inj (by omega) (by omega) hjj
  have e : [glsLastName 0 o, glsLastName 1 o, glsLastName 2 o, glsLastName 3 o][r] =
      glsLastName r o := by
    interval_cases r <;> rfl
  rw [e, glsLast_iff r o hr ho] at hlast
  have L1 := (lsCalls_sound hlast).1
  intro j hj
  rcases Nat.lt_or_ge j (4 * n) with hjn | hjn
  · -- the loop's
    have hne : 1 + gen ^ n ≠ 0 := by
      intro h0'
      have := gen_pow_inj (by omega) (by decide) ((e_add_eq_zero_iff.mp h0').symm.trans
        (pow_zero gen).symm)
      omega
    have hrel := hloop hne
    rw [← pow_zero gen] at hrel
    obtain ⟨m', -, hN, hall⟩ := tb_loop_sound
      (B := fun x ↦ ∀ p < 4, coreProgram.Rel rd (glLayerName p o) [layers, rounds, pts, x,
        x * x * (x * x) * gen ^ p, start, gmu, tabs, stream] [])
      (fun d x hx => by
        rw [glsLoop_iff o ho] at hx
        obtain ⟨h1, -, h2, -⟩ := lsCalls_sound hx
        refine ⟨fun p hp => ?_, h2⟩
        have := relN_le_rel coreProgram d _ _ _ (h1 p hp)
        simpa using this) 0 hrel
    have hnm : n ≤ m' := by
      by_contra hc
      have := gen_pow_inj (by omega) (by omega) hN
      omega
    have := hall (j / 4) (by omega) (by omega) (j % 4) (Nat.mod_lt _ (by omega))
    rwa [show gen ^ (j / 4) * gen ^ (j / 4) * (gen ^ (j / 4) * gen ^ (j / 4)) * gen ^ (j % 4) =
      gen ^ j by simp only [← pow_add]; congr 1; omega] at this
  · -- the last `r`
    have := L1 (j - 4 * n) (by omega)
    rw [Nat.zero_add, show gen ^ n * gen ^ n * (gen ^ n * gen ^ n) * gen ^ (j - 4 * n) = gen ^ j by
      simp only [← pow_add]; congr 1; omega] at this
    rwa [show j % 4 = j - 4 * n by omega, show j / 4 = n by omega]

/-- **Every layer below `4n + r` is a step of two levels.** -/
theorem gls_lyB {o n r : ℕ} (ho : o < 2) (hr : r < 4) (hn : 4 * n + r < 2 ^ 30) {rd : Reader}
    {layers rounds pts gmu tabs stream : E} {rets : List E}
    (h : coreProgram.Rel rd (glsName o) [layers, rounds, pts, gen ^ n, gen ^ r, gen ^ (2 - o), gmu,
      tabs, stream] rets) :
    ∀ j < 4 * n + r, LyB rd o layers pts j := by
  intro j hj
  have hL := gls_calls ho hr (by omega) h j hj
  obtain ⟨m, p, hp, rfl⟩ : ∃ m p, p < 4 ∧ j = 4 * m + p :=
    ⟨j / 4, j % 4, Nat.mod_lt _ (by omega), by omega⟩
  rw [show (4 * m + p) % 4 = p by omega, show (4 * m + p) / 4 = m by omega] at hL
  exact gl_layer hp ho (by omega) hL

end
end LeanVM.Guest.Functions.Tables
