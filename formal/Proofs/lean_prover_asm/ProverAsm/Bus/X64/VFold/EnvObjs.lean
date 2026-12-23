module

public import ProverAsm.Bus.X64.VFold.Entry
public import ProverAsm.Bus.X64.Kit
import all ProverAsm.Contract.Bus.Lanes

/-!
# `vertical::fold`'s task: the environment's objects

The env block's seven words (`envW`) point to the objects the task reads (`envSz`): the tasks'
`Vec`, the `SplitEq`'s header, the output counts, the coarsened runs' `Vec`s, the inputs, the
challenge, the outputs' addresses. `env_objs`: each not wrapping, data memory, within the bytes the
task reads. `load_usize`: an environment's load of a `usize`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Bus.X64
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

set_option Elab.async false

@[expose] public section

/-- The env block's word `j`. -/
def envW (m0 : MachineData) (j : Nat) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) (8 * j))

/-- The sizes of the objects the env block's words point to. -/
def envSz : List Nat := [24, 80, 24, 72, 120, 192, 24]

/-- A `usize` the environment loads is its value. -/
theorem load_usize {env : Env} {r o n : Nat} (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) :
    env.load r o 8 = BitVec.ofNat 64 n := by
  rw [← word_of_usizeAt h]
  refine (ProverAsm.Commit.X64.word_of_bytes fun t ht => ?_).symm
  rw [byteOf_load ht le_rfl, ← addr_add, h.2 t (by rw [NativeRustc.length_wordBytes]; exact ht)]
  rfl

/-- `n` bytes from `a`, each among the 8 of some `usize`, are data memory. -/
theorem mapped_cover {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, ∃ o v, o ≤ j ∧ j < o + 8 ∧ UsizeAt d (off a o) v) : Mapped d a n := fun j hj => by
  obtain ⟨o, v, h1, h2, hu⟩ := h j hj
  have := UsizeAt.mapped hu (j - o) (by omega)
  rwa [off, addr_add, show o + (j - o) = j by omega] at this

theorem off_off (a : BitVec 64) (b c : Nat) : off (off a b) c = off a (b + c) := addr_add a b c

/-- A `Vec`'s header: its three words. -/
theorem VecAt.words {d : DataMem} {a p : BitVec 64} {len : Nat} (h : VecAt d a p len) :
    ∀ w < 3, ∃ v, UsizeAt d (off a (8 * w)) v := by
  obtain ⟨cap, h0, h1, h2, -⟩ := h
  intro w hw
  match w, hw with
  | 0, _ => exact ⟨cap, by rw [show off a (8 * 0) = a by simp [off]]; exact h0⟩
  | 1, _ => exact ⟨_, h1⟩
  | 2, _ => exact ⟨_, h2⟩

/-- `k` blocks of `s` bytes from `a`, each covered by `usize`s, are data memory. -/
theorem mapped_blocks {d : DataMem} {a : BitVec 64} {k s : Nat}
    (h : ∀ t < k, ∀ j < s, ∃ o v, o ≤ j ∧ j < o + 8 ∧ UsizeAt d (off (off a (s * t)) o) v) :
    Mapped d a (s * k) :=
  mapped_cover fun j hj => by
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hj
    obtain ⟨o, v, h1, h2, hu⟩ := h (j / s) (Nat.div_lt_of_lt_mul hj) (j % s)
      (Nat.mod_lt _ hs)
    rw [off_off] at hu
    exact ⟨s * (j / s) + o, v, by have := Nat.div_add_mod j s; omega,
      by have := Nat.div_add_mod j s; omega, hu⟩

/-- Three words' blocks. -/
theorem words3 {d : DataMem} {a : BitVec 64} (h : ∀ w < 3, ∃ v, UsizeAt d (off a (8 * w)) v) :
    ∀ j < 24, ∃ o v, o ≤ j ∧ j < o + 8 ∧ UsizeAt d (off a o) v := fun j hj => by
  obtain ⟨v, hv⟩ := h (j / 8) (by omega)
  exact ⟨8 * (j / 8), v, by omega, by omega, hv⟩

/-- An `F192x4`'s bytes are data memory. -/
theorem X4At.mapped {d : DataMem} {a : BitVec 64} {v : Fin 4 → E} (h : X4At d a v) :
    Mapped d a 96 := by
  obtain ⟨x, hb, -⟩ := h
  intro j hj
  rw [hb j (by rw [regBytes_length]; omega)]
  rfl

section
variable [Host] {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- **The environment's objects**: each not wrapping, data memory, within the bytes the task
reads. -/
theorem env_objs (hpre : VFoldPre S inputs r eq dst i inp m0) {j : Nat} (hj : j < 7) :
    NoWrap (envW m0 j) envSz[j]! ∧ Mapped m0.dmem (envW m0 j) envSz[j]! ∧ Within inp (envW m0 j) envSz[j]! := by
  obtain ⟨tv, e, n, o, i', x, q, tp, h0, h1, h2, h3, h4, h5, h6, hvec, -, ntv, -, nn, no, ni, nx, nq,
    -, -, wtv, -, wn, wo, wi, wx, wq, -, hseq, hx8, ht⟩ := env_m0 hpre
  have hw : ∀ {j : Nat} {b : BitVec 64}, PtrAt m0.dmem (off (reg m0 .rsi) (8 * j)) b → envW m0 j = b :=
    fun h => by rw [envW, word_of_usizeAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h0' : PtrAt m0.dmem (off (reg m0 .rsi) (8 * 0)) tv := by
    rw [show off (reg m0 .rsi) (8 * 0) = reg m0 .rsi by simp [off]]; exact h0
  match j, hj with
  | 0, _ =>
    show NoWrap (envW m0 0) 24 ∧ Mapped m0.dmem (envW m0 0) 24 ∧ Within inp (envW m0 0) 24
    rw [hw h0']
    exact ⟨ntv, mapped_cover (words3 (VecAt.words hvec)), wtv⟩
  | 1, _ =>
    show NoWrap (envW m0 1) 80 ∧ Mapped m0.dmem (envW m0 1) 80 ∧ Within inp (envW m0 1) 80
    rw [hw (j := 1) h1]
    obtain ⟨⟨⟨⟨lp, hlo, -⟩, ⟨hp, hhi, -⟩, hlb⟩, hwe, -⟩, he, lp8, hl8, -⟩ := hseq
    refine ⟨he, mapped_cover fun j hj => ?_, hwe⟩
    rcases Nat.lt_or_ge j 24 with h24 | h24
    · exact words3 (VecAt.words hlo) j h24
    rcases Nat.lt_or_ge j 48 with h48 | h48
    · obtain ⟨o', v, a1, a2, hu⟩ := words3 (VecAt.words hhi) (j - 24) (by omega)
      rw [off_off] at hu
      exact ⟨24 + o', v, by omega, by omega, hu⟩
    rcases Nat.lt_or_ge j 72 with h72 | h72
    · obtain ⟨o', v, a1, a2, hu⟩ := words3 (VecAt.words hl8) (j - 48) (by omega)
      rw [off_off] at hu
      exact ⟨48 + o', v, by omega, by omega, hu⟩
    · exact ⟨72, _, h72, by omega, hlb⟩
  | 2, _ =>
    show NoWrap (envW m0 2) 24 ∧ Mapped m0.dmem (envW m0 2) 24 ∧ Within inp (envW m0 2) 24
    rw [hw (j := 2) h2]
    refine ⟨nn, mapped_cover fun j hj => ?_, wn⟩
    exact ⟨8 * (j / 8), _, by omega, by omega, (ht ⟨j / 8, by omega⟩).1⟩
  | 3, _ =>
    show NoWrap (envW m0 3) 72 ∧ Mapped m0.dmem (envW m0 3) 72 ∧ Within inp (envW m0 3) 72
    rw [hw (j := 3) h3]
    refine ⟨no, mapped_blocks (k := 3) (s := 24) fun t htt => ?_, wo⟩
    obtain ⟨-, ⟨p, hv, -⟩, -⟩ := ht ⟨t, htt⟩
    exact words3 (VecAt.words hv)
  | 4, _ =>
    show NoWrap (envW m0 4) 120 ∧ Mapped m0.dmem (envW m0 4) 120 ∧ Within inp (envW m0 4) 120
    rw [hw (j := 4) h4]
    refine ⟨ni, fun j hj => ?_, wi⟩
    obtain ⟨-, -, ⟨hm, -⟩, -⟩ := ht ⟨j / 40, by omega⟩
    have := hm (j % 40) (by omega)
    rwa [off, addr_add, show 40 * (j / 40) + j % 40 = j by omega] at this
  | 5, _ =>
    show NoWrap (envW m0 5) 192 ∧ Mapped m0.dmem (envW m0 5) 192 ∧ Within inp (envW m0 5) 192
    rw [hw (j := 5) h5]
    refine ⟨nx, fun j hj => ?_, wx⟩
    rcases Nat.lt_or_ge j 96 with h96 | h96
    · exact X4At.mapped hx8.1 j h96
    · have := X4At.mapped hx8.2 (j - 96) (by omega)
      rwa [off, addr_add, show 96 + (j - 96) = j by omega] at this
  | 6, _ =>
    show NoWrap (envW m0 6) 24 ∧ Mapped m0.dmem (envW m0 6) 24 ∧ Within inp (envW m0 6) 24
    rw [hw (j := 6) h6]
    refine ⟨nq, mapped_cover fun j hj => ?_, wq⟩
    exact ⟨8 * (j / 8), _, by omega, by omega, (ht ⟨j / 8, by omega⟩).2.2.2⟩

end

end

end ProverAsm.Bus.X64.VFold
