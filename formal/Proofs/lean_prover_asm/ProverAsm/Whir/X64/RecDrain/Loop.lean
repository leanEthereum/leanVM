module

public import ProverAsm.Whir.X64.RecDrain.Call

/-!
# The trampoline: the loops' facts

The sums the loops build (`dotPart`: a chunk's first rows, `slotSum`'s steps), the slot's value as
the registers hold it (`Cur`), and the facts of the cuts past the call: `Cm` (every cut), `Lp`
(the chunks' loop: the chunk `t`, its multiples, the frame's words), `POh` at the chunks' loop
head, `Rw` within a chunk (row `j`), `RowB` (the rows' regions), `Acc` (the sum so far), `PIn`
in an inner loop (`P8`, `P15` at their heads), `PX` at the slot's write-back.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Field.Lanes (lw0 lw1 lw2)

set_option Elab.async false

@[expose] public section

/-! ## The sums -/

/-- A chunk's rows. -/
abbrev rowsOf (n t : Nat) : Nat := chunkHi n t - chunkLo t

/-- The sum of the first `j` rows of chunk `t`, from `0`. -/
def dotPart (p eq : List E) (t j : Nat) : E :=
  (List.range' (chunkLo t) j).foldl (fun a i => a + p.getD i 0 * eq.getD i 0) 0

theorem dotPart_zero (p eq : List E) (t : Nat) : dotPart p eq t 0 = 0 := rfl

theorem dotPart_succ (p eq : List E) (t j : Nat) :
    dotPart p eq t (j + 1) =
      dotPart p eq t j + p.getD (chunkLo t + j) 0 * eq.getD (chunkLo t + j) 0 := by
  unfold dotPart
  rw [List.range'_concat, List.foldl_append, Nat.one_mul]
  rfl

theorem dotChunk_eq (p eq : List E) (t : Nat) :
    dotChunk p eq t = dotPart p eq t (rowsOf p.length t) := rfl

/-- One more chunk folded into the slot. -/
def addChunk (p eq : List E) (o : Option E) (t : Nat) : Option E :=
  some (match o with
    | none => dotChunk p eq t
    | some a => a + dotChunk p eq t)

theorem slotSum_succ (p eq : List E) (old : Option E) {s t : Nat} (h : s ≤ t) :
    slotSum p eq old s (t + 1) = addChunk p eq (slotSum p eq old s t) t := by
  unfold slotSum
  rw [show t + 1 - s = (t - s) + 1 by omega, List.range'_concat, List.foldl_append, Nat.one_mul,
    show s + (t - s) = t by omega]
  rfl

theorem slotSum_self (p eq : List E) (old : Option E) (s : Nat) : slotSum p eq old s s = old := by
  simp [slotSum]

theorem slotSum_isSome (p eq : List E) (old : Option E) {s t : Nat} (h : s < t) :
    ∃ x, slotSum p eq old s t = some x := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [slotSum_succ p eq old (by omega)]
  exact ⟨_, rfl⟩

/-! ## The slot's value in the registers -/

/-- The slot's value `o` as R9 (its tag's low bit, ghost 35), XMM0 and RCX (36 to 38) hold it. -/
def Cur (o : Option E) (g : Nat → BitVec 64) : Prop :=
  match o with
  | none => (g 35).toNat % 2 = 0
  | some x => (g 35).toNat % 2 = 1 ∧ g 36 = lw0 x ∧ g 37 = lw1 x ∧ g 38 = lw2 x

/-- The slot's value at the entry. -/
abbrev old [Kraken.Labels] (m0 : MachineData) (P : Prm) (c : Claim) : Option E :=
  optOf m0.dmem (P.slot c.worker)

/-! ## The cuts' facts -/

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : Prm) (c : Claim)

/-- **Every cut past the call**: the runtime at some `σ1` with the entry's live blocks, the bases. -/
def Cm (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∃ σ1, RtAt rt σ0 m0 σ1 d ∧ σ1.live = σ0.live) ∧ Bases P c g

/-- **The chunks' loop**, at chunk `t`: its multiples (30 to 34), the frame's words (39 to 44). -/
def Lp (g : Nat → BitVec 64) (t : Nat) : Prop :=
  c.start ≤ t ∧ t < c.stop ∧ g 30 = BitVec.ofNat 64 t ∧ g 31 = BitVec.ofNat 64 (2048 * (t + 1)) ∧
    g 32 = -BitVec.ofNat 64 (2048 * t) ∧ g 33 = -BitVec.ofNat 64 (49152 * t) ∧
    g 34 = BitVec.ofNat 64 (49152 * (t - c.start)) ∧
    g 39 = P.ev ∧ g 40 = BitVec.ofNat 64 P.p.length ∧ g 41 = BitVec.ofNat 64 (49152 * c.start + 16) ∧
    g 42 = P.pv ∧ g 43 = P.base ∧ g 44 = BitVec.ofNat 64 (slotBytes * c.worker)

/-- **At the chunks' loop head**: chunk `t`, the slot's value the claim's sum so far. -/
def POh : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Cm rt σ0 m0 P c g d ∧ ∃ t, Lp P c g t ∧
    Cur (slotSum P.p P.eq (old m0 P c) c.start t) g

/-- **Within chunk `t`, at row `j`**: the rows' pointers (45, 46, plus the chunk's offset), the
row's offset (47), minus the rows left (48), the rows' bases (52, 53). -/
def Rw (g : Nat → BitVec 64) (t j : Nat) : Prop :=
  j < rowsOf P.p.length t ∧ g 45 = P.ep + BitVec.ofNat 64 (49152 * (t - c.start)) ∧
    g 46 = P.pp + BitVec.ofNat 64 (49152 * (t - c.start)) ∧
    g 47 = BitVec.ofNat 64 (49152 * c.start + 16 + 24 * j) ∧
    g 48 = -BitVec.ofNat 64 (rowsOf P.p.length t - j)

/-- The sum so far `x`: RDI or RCX (49) and the lanes of XMM2 or XMM0 (50, 51). -/
def Acc (x : E) (g : Nat → BitVec 64) : Prop := g 49 = lw2 x ∧ g 50 = lw0 x ∧ g 51 = lw1 x

/-- The rows' regions at row `j` of chunk `t`. -/
def RowB (g : Nat → BitVec 64) (t j : Nat) : Prop :=
  g 52 = P.pp + BitVec.ofNat 64 (24 * (chunkLo t + j)) ∧ g 53 = P.ep + BitVec.ofNat 64 (24 * (chunkLo t + j))

/-- The product of row `j` of chunk `t`. -/
abbrev prodAt (p eq : List E) (t j : Nat) : E := p.getD (chunkLo t + j) 0 * eq.getD (chunkLo t + j) 0

/-- The slot holds a value `x` before chunk `t`, in XMM0 and RCX (`.LBB677_8`). -/
def Sl8 (g : Nat → BitVec 64) (t : Nat) : Prop :=
  ∃ x, slotSum P.p P.eq (old m0 P c) c.start t = some x ∧ Cur (some x) g

/-- The slot holds no value before chunk `t` (`.LBB677_15`). -/
def Sl15 (_ : Nat → BitVec 64) (t : Nat) : Prop := slotSum P.p P.eq (old m0 P c) c.start t = none

/-- **In an inner loop, at row `j` of chunk `t`**: the slot as `Sl` says, the chunk's sum so far,
the row's product as `F` says. -/
def PIn (Sl : (Nat → BitVec 64) → Nat → Prop) (F : E → (Nat → BitVec 64) → Prop) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Cm rt σ0 m0 P c g d ∧ ∃ t j, Lp P c g t ∧ Rw P c g t j ∧ RowB P g t j ∧ Sl g t ∧
    Acc (dotPart P.p P.eq t j) g ∧ F (prodAt P.p P.eq t j) g

/-- **At `.LBB677_8`'s head.** -/
abbrev P8 : (Nat → BitVec 64) → MachineData → Prop := PIn rt σ0 m0 P c (Sl8 m0 P c) fun _ _ => True

/-- **At `.LBB677_15`'s head.** -/
abbrev P15 : (Nat → BitVec 64) → MachineData → Prop := PIn rt σ0 m0 P c (Sl15 m0 P c) fun _ _ => True

/-- **The slot written back**: the claim's sum `x`, the tag `1`. -/
def PX : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Cm rt σ0 m0 P c g d ∧ ∃ x, slotSum P.p P.eq (old m0 P c) c.start c.stop = some x ∧
    g 72 = 1#64 ∧ g 73 = lw0 x ∧ g 74 = lw1 x ∧ g 75 = lw2 x

end

end

end ProverAsm.Whir.X64.RecDrain
