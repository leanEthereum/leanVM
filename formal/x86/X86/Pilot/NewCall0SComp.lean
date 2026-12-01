module

public import X86.Pilot.NewCall0SCuts2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's steps and their composition

One Prop per step between `NewCall0SCuts1` and `NewCall0SCuts2`'s cuts (`S42` from the head to `push_packed`'s
return, then `S520` to `S1237`), each to the cuts its walk's leaves reach. `sbranch` composes them by one loop over a
rank that every step raises (`rk`); `sphOk_of` gives `NewCall0Model.SphOk` for the slots' meaning
`NewCall0XModel.RVg` with a leanSPHINCS slot's (`NewCall0SModel.RVs`) and the precondition `NewCall0XModel.Pg` with
`NewCall0SModel.PS`.
-/

namespace X86.Pilot.NewCall0SComp

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts

@[expose] public section

/-- A cut of the branch and its indices. -/
inductive Pt where
  | p520 | p527 | p531 | p536 | p540 | p544 | p549 (j : Nat) | p557 (j : Nat) | p562 (j : Nat) | p565 (j : Nat)
  | p624 | p628 | p634 | p635 (c : Nat) | p641 (c : Nat) | p654 (c : Nat) | p678 (c : Nat) | p682 (c : Nat) (z : Nat)
  | p704 (c : Nat) (z : Nat) | p720 (c : Nat) (z : Nat) | p740 (c : Nat) (z : Nat) | p761 | p775 | p782 (l : Nat)
  | p790 (l : Nat) (q : Nat) | p831 (l : Nat) | p835 (l : Nat) | p839 (l : Nat) | p843 (l : Nat) | p847 (l : Nat)
  | p851 (l : Nat) | p858 (l : Nat) | p861 (l : Nat) | p895 (l : Nat) (c : Nat) | p917 (l : Nat) (c : Nat) (f : Nat)
  | p938 (l : Nat) (c : Nat) (f : Nat) | p959 (l : Nat) | p974 (l : Nat) | p1019 (l : Nat) | p1024 (l : Nat)
  | p1029 (l : Nat) | p1038 (l : Nat) (g : Nat) | p1043 (l : Nat) (g : Nat) | p1055 (l : Nat) (g : Nat)
  | p1063 (l : Nat) | p1067 (l : Nat) (c : Nat) | p1074 (l : Nat) (c : Nat) | p1079 (l : Nat)
  | p1092 (l : Nat) (z : Nat) | p1109 (l : Nat) (z : Nat) | p1123 (l : Nat) (z : Nat) | p1138 (l : Nat) (z : Nat)
  | p1233 | p1237

/-- A cut's rank: every step raises it. -/
def rk : Pt → Nat
  | .p520 => 1
  | .p527 => 2
  | .p531 => 3
  | .p536 => 4
  | .p540 => 5
  | .p544 => 6
  | .p549 j => 10 + 4 * j
  | .p557 j => 11 + 4 * j
  | .p562 j => 12 + 4 * j
  | .p565 j => 13 + 4 * j
  | .p624 => 20
  | .p628 => 21
  | .p634 => 22
  | .p635 c => 30 + 2 * c
  | .p641 c => 31 + 2 * c
  | .p654 c => 100 + 100 * c
  | .p678 c => 101 + 100 * c
  | .p682 c z => 102 + 100 * c + 4 * z
  | .p704 c z => 103 + 100 * c + 4 * z
  | .p720 c z => 104 + 100 * c + 4 * z
  | .p740 c z => 105 + 100 * c + 4 * z
  | .p761 => 3000
  | .p775 => 3001
  | .p782 l => (4000 + 10000 * l)
  | .p790 l q => (4000 + 10000 * l) + 1 + q
  | .p831 l => (4000 + 10000 * l) + 10
  | .p835 l => (4000 + 10000 * l) + 11
  | .p839 l => (4000 + 10000 * l) + 12
  | .p843 l => (4000 + 10000 * l) + 13
  | .p847 l => (4000 + 10000 * l) + 14
  | .p851 l => (4000 + 10000 * l) + 15
  | .p858 l => (4000 + 10000 * l) + 16
  | .p861 l => (4000 + 10000 * l) + 17
  | .p895 l c => (4000 + 10000 * l) + 100 + 10 * c
  | .p917 l c f => (4000 + 10000 * l) + 101 + 10 * c + 2 * f
  | .p938 l c f => (4000 + 10000 * l) + 102 + 10 * c + 2 * f
  | .p959 l => (4000 + 10000 * l) + 800
  | .p974 l => (4000 + 10000 * l) + 801
  | .p1019 l => (4000 + 10000 * l) + 802
  | .p1024 l => (4000 + 10000 * l) + 803
  | .p1029 l => (4000 + 10000 * l) + 804
  | .p1038 l g => (4000 + 10000 * l) + 900 + 4 * g
  | .p1043 l g => (4000 + 10000 * l) + 901 + 4 * g
  | .p1055 l g => (4000 + 10000 * l) + 902 + 4 * g
  | .p1063 l => (4000 + 10000 * l) + 1000
  | .p1067 l c => (4000 + 10000 * l) + 1100 + 2 * c
  | .p1074 l c => (4000 + 10000 * l) + 1101 + 2 * c
  | .p1079 l => (4000 + 10000 * l) + 1300
  | .p1092 l z => (4000 + 10000 * l) + 1400 + 4 * z
  | .p1109 l z => (4000 + 10000 * l) + 1401 + 4 * z
  | .p1123 l z => (4000 + 10000 * l) + 1402 + 4 * z
  | .p1138 l z => (4000 + 10000 * l) + 1403 + 4 * z
  | .p1233 => 30000
  | .p1237 => 30001

section
variable [AllocModel] [XHostV]

/-- The cut `p`. -/
def XAt (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : Pt → MachineState → Prop
  | .p520 => X520 k m i d0
  | .p527 => XZ k m i d0 527 0
  | .p531 => XZ k m i d0 531 16
  | .p536 => XZ k m i d0 536 32
  | .p540 => XZ k m i d0 540 48
  | .p544 => XZ k m i d0 544 80
  | .p549 j => X549 k m i d0 j
  | .p557 j => XC k m i d0 557 j
  | .p562 j => XC k m i d0 562 j
  | .p565 j => X565 k m i d0 j
  | .p624 => X624 k m i d0
  | .p628 => X628 k m i d0
  | .p634 => XS k m i d0 634 0 0
  | .p635 c => XS k m i d0 635 c c
  | .p641 c => XS k m i d0 641 c (c + 1)
  | .p654 c => X654 k m i d0 c
  | .p678 c => X678 k m i d0 c
  | .p682 c z => X682 k m i d0 c z
  | .p704 c z => X704 k m i d0 c z
  | .p720 c z => X720 k m i d0 c z
  | .p740 c z => X740 k m i d0 c z
  | .p761 => X761 k m i d0
  | .p775 => X775 k m i d0
  | .p782 l => X782 k m i d0 l
  | .p790 l q => X790 k m i d0 l q
  | .p831 l => XE k m i d0 l 831 0 0
  | .p835 l => XE k m i d0 l 835 16 0
  | .p839 l => XE k m i d0 l 839 48 0
  | .p843 l => XE k m i d0 l 843 48 48
  | .p847 l => XE k m i d0 l 847 48 64
  | .p851 l => XE k m i d0 l 851 64 64
  | .p858 l => XE k m i d0 l 858 68 64
  | .p861 l => X861 k m i d0 l
  | .p895 l c => X895 k m i d0 l c
  | .p917 l c f => X917 k m i d0 l c f
  | .p938 l c f => X938 k m i d0 l c f
  | .p959 l => X959 k m i d0 l
  | .p974 l => X974 k m i d0 l
  | .p1019 l => X1019 k m i d0 l
  | .p1024 l => X1024 k m i d0 l
  | .p1029 l => X1029 k m i d0 l
  | .p1038 l g => X1038 k m i d0 l g
  | .p1043 l g => X1043 k m i d0 l g
  | .p1055 l g => X1055 k m i d0 l g
  | .p1063 l => X1063 k m i d0 l
  | .p1067 l c => XV k m i d0 l 1067 c c
  | .p1074 l c => XV k m i d0 l 1074 c (c + 1)
  | .p1079 l => X1079 k m i d0 l
  | .p1092 l z => X1092 k m i d0 l z
  | .p1109 l z => X1109 k m i d0 l z
  | .p1123 l z => X1123 k m i d0 l z
  | .p1138 l z => X1138 k m i d0 l z
  | .p1233 => X1233 k m i d0
  | .p1237 => X1237 k m i d0

/-- The store with a leanSPHINCS slot's meaning. -/
abbrev JS (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : MachineState → Prop := AtJ k m RVs BLs i d0

/-! ## The steps -/

/-- To `push_packed("sp_rand")`'s return (42 to 520). -/
def S42 (k : Nat) : Prop :=
  ∀ m, Pre m → PX m → PS m → ∀ i st, nC m + nX m ≤ i → AtH k m i st →
    Eventually (stepX) (X520 k m i st.data.dmem) st

/-- A step from the cut family `A` to the cuts `B`. -/
def Stp {ι : Type} (A : MachineData → Nat → DataMem → ι → MachineState → Prop)
    (B : MachineData → Nat → DataMem → ι → MachineState → Prop) : Prop :=
  ∀ m, Pre m → PS m → ∀ i d0 j st, A m i d0 j st → Eventually (stepX) (B m i d0 j) st

/-- `memset` of `H_msg`'s hasher (520 to 527). -/
def S520 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X520 k m i d0)
    (fun m i d0 (_ : Unit) => XZ k m i d0 527 0)

/-- Absorbing the randomizer (527 to 531). -/
def S527 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => XZ k m i d0 527 0)
    (fun m i d0 (_ : Unit) => XZ k m i d0 531 16)

/-- Absorbing `PK.seed` (531 to 536). -/
def S531 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => XZ k m i d0 531 16)
    (fun m i d0 (_ : Unit) => XZ k m i d0 536 32)

/-- Absorbing `PK.root` (536 to 540). -/
def S536 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => XZ k m i d0 536 32)
    (fun m i d0 (_ : Unit) => XZ k m i d0 540 48)

/-- Absorbing the message (540 to 544). -/
def S540 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => XZ k m i d0 540 48)
    (fun m i d0 (_ : Unit) => XZ k m i d0 544 80)

/-- To `H_msg`'s loop (544 to 549). -/
def S544 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => XZ k m i d0 544 80)
    (fun m i d0 (_ : Unit) => X549 k m i d0 0)

/-- The hasher's clone (549 to 557). -/
def S549 (k : Nat) : Prop :=
  Stp (fun m i d0 j => X549 k m i d0 j)
    (fun m i d0 j => XC k m i d0 557 j)

/-- The counter's `update` (557 to 562). -/
def S557 (k : Nat) : Prop :=
  Stp (fun m i d0 j => XC k m i d0 557 j)
    (fun m i d0 j => XC k m i d0 562 j)

/-- `finalize` (562 to 565). -/
def S562 (k : Nat) : Prop :=
  Stp (fun m i d0 j => XC k m i d0 562 j)
    (fun m i d0 j => X565 k m i d0 j)

/-- The output's copy, the next call or `digest_fields` and the leaves' copy (565 to 549 or 624). -/
def S565 (k : Nat) : Prop :=
  Stp (fun m i d0 j => X565 k m i d0 j)
    (fun m i d0 j st => X549 k m i d0 (j + 1) st ∨ X624 k m i d0 st)

/-- `exponent_bytes` of the unused bytes (624 to 628). -/
def S624 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X624 k m i d0)
    (fun m i d0 (_ : Unit) => X628 k m i d0)

/-- Pushing `sp_unused` (628 to 634). -/
def S628 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X628 k m i d0)
    (fun m i d0 (_ : Unit) => XS k m i d0 634 0 0)

/-- To the secrets' loop (634 to 635). -/
def S634 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => XS k m i d0 634 0 0)
    (fun m i d0 (_ : Unit) => XS k m i d0 635 0 0)

/-- Pushing secret `c` (635 to 641). -/
def S635 (k : Nat) : Prop :=
  Stp (fun m i d0 c => XS k m i d0 635 c c)
    (fun m i d0 c => XS k m i d0 641 c (c + 1))

/-- The next secret or FORS (641 to 635 or 654). -/
def S641 (k : Nat) : Prop :=
  Stp (fun m i d0 c => XS k m i d0 641 c (c + 1))
    (fun m i d0 c st => XS k m i d0 635 (c + 1) (c + 1) st ∨ X654 k m i d0 0 st)

/-- Tree `c`'s leaf (654 to 678). -/
def S654 (k : Nat) : Prop :=
  Stp (fun m i d0 c => X654 k m i d0 c)
    (fun m i d0 c => X678 k m i d0 c)

/-- To the path (678 to 682). -/
def S678 (k : Nat) : Prop :=
  Stp (fun m i d0 c => X678 k m i d0 c)
    (fun m i d0 c => X682 k m i d0 c 1)

/-- The children, `malloc` (682 to 704). -/
def S682 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X682 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X704 k m i d0 j.1 j.2)

/-- Pushing the children (704 to 720). -/
def S704 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X704 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X720 k m i d0 j.1 j.2)

/-- The node (720 to 740). -/
def S720 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X720 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X740 k m i d0 j.1 j.2)

/-- The next height, the root's store and the next tree, or the roots' copy (740 to 682, 654 or 761). -/
def S740 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X740 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) st => X682 k m i d0 j.1 (j.2 + 1) st ∨ X654 k m i d0 (j.1 + 1) st ∨ X761 k m i d0 st)

/-- The FORS key (761 to 775). -/
def S761 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X761 k m i d0)
    (fun m i d0 (_ : Unit) => X775 k m i d0)

/-- To the layers (775 to 782). -/
def S775 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X775 k m i d0)
    (fun m i d0 (_ : Unit) => X782 k m i d0 0)

/-- Layer `l`'s key and `Enc`'s `memset`, or the heights' sum (782 to 831 or 790). -/
def S782 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X782 k m i d0 l)
    (fun m i d0 l st => XE k m i d0 l 831 0 0 st ∨ X790 k m i d0 l 0 st)

/-- The heights' sum, then the key and `memset` (790 to 790 or 831). -/
def S790 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X790 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) st => X790 k m i d0 j.1 (j.2 + 1) st ∨ XE k m i d0 j.1 831 0 0 st)

/-- Absorbing `PK.seed` (831 to 835). -/
def S831 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 831 0 0)
    (fun m i d0 l => XE k m i d0 l 835 16 0)

/-- Absorbing the address (835 to 839). -/
def S835 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 835 16 0)
    (fun m i d0 l => XE k m i d0 l 839 48 0)

/-- The clone (839 to 843). -/
def S839 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 839 48 0)
    (fun m i d0 l => XE k m i d0 l 843 48 48)

/-- Absorbing the message (843 to 847). -/
def S843 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 843 48 48)
    (fun m i d0 l => XE k m i d0 l 847 48 64)

/-- The clone back (847 to 851). -/
def S847 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 847 48 64)
    (fun m i d0 l => XE k m i d0 l 851 64 64)

/-- Absorbing the counter (851 to 858). -/
def S851 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 851 64 64)
    (fun m i d0 l => XE k m i d0 l 858 68 64)

/-- `finalize` (858 to 861). -/
def S858 (k : Nat) : Prop :=
  Stp (fun m i d0 l => XE k m i d0 l 858 68 64)
    (fun m i d0 l => X861 k m i d0 l)

/-- The digits and their sum: the chains, or the streams' drop (861 to 895 or 1233). -/
def S861 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X861 k m i d0 l)
    (fun m i d0 l st => X895 k m i d0 l 0 st ∨ X1233 k m i d0 st)

/-- Chain `c`'s head: its steps, or (digit 3) the next chain or the ends' copy (895 to 917, 895 or 959). -/
def S895 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X895 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) st => X917 k m i d0 j.1 j.2 (dgt (enL m i j.1) j.2) st ∨
      X895 k m i d0 j.1 (j.2 + 1) st ∨ X959 k m i d0 j.1 st)

/-- A chain step (917 to 938). -/
def S917 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat × Nat) => X917 k m i d0 j.1 j.2.1 j.2.2)
    (fun m i d0 (j : Nat × Nat × Nat) => X938 k m i d0 j.1 j.2.1 j.2.2)

/-- The next step, or the end's store and the next chain or the ends' copy (938 to 917, 895 or 959). -/
def S938 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat × Nat) => X938 k m i d0 j.1 j.2.1 j.2.2)
    (fun m i d0 (j : Nat × Nat × Nat) st => X917 k m i d0 j.1 j.2.1 (j.2.2 + 1) st ∨ X895 k m i d0 j.1 (j.2.1 + 1) st ∨
      X959 k m i d0 j.1 st)

/-- The one-time key's leaf (959 to 974). -/
def S959 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X959 k m i d0 l)
    (fun m i d0 l => X974 k m i d0 l)

/-- The digits' copies, `exponent_bytes` of the counter (974 to 1019). -/
def S974 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X974 k m i d0 l)
    (fun m i d0 l => X1019 k m i d0 l)

/-- Pushing `sp_counter` (1019 to 1024). -/
def S1019 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X1019 k m i d0 l)
    (fun m i d0 l => X1024 k m i d0 l)

/-- `digit_hints` (1024 to 1029). -/
def S1024 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X1024 k m i d0 l)
    (fun m i d0 l => X1029 k m i d0 l)

/-- To the hints' pushes (1029 to 1038). -/
def S1029 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X1029 k m i d0 l)
    (fun m i d0 l => X1038 k m i d0 l 0)

/-- Hint `g`'s `malloc` (1038 to 1043). -/
def S1038 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1038 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X1043 k m i d0 j.1 j.2)

/-- Pushing hint `g` (1043 to 1055). -/
def S1043 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1043 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X1055 k m i d0 j.1 j.2)

/-- The next hint, or freeing the hints' vector (1055 to 1038 or 1063). -/
def S1055 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1055 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) st => X1038 k m i d0 j.1 (j.2 + 1) st ∨ X1063 k m i d0 j.1 st)

/-- To the chain values (1063 to 1067). -/
def S1063 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X1063 k m i d0 l)
    (fun m i d0 l => XV k m i d0 l 1067 0 0)

/-- Pushing chain value `c` (1067 to 1074). -/
def S1067 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => XV k m i d0 j.1 1067 j.2 j.2)
    (fun m i d0 (j : Nat × Nat) => XV k m i d0 j.1 1074 j.2 (j.2 + 1))

/-- The next value, or `path_range` (1074 to 1067 or 1079). -/
def S1074 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => XV k m i d0 j.1 1074 j.2 (j.2 + 1))
    (fun m i d0 (j : Nat × Nat) st => XV k m i d0 j.1 1067 (j.2 + 1) (j.2 + 1) st ∨ X1079 k m i d0 j.1 st)

/-- To `tree_fold` (1079 to 1092). -/
def S1079 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X1079 k m i d0 l)
    (fun m i d0 l => X1092 k m i d0 l 1)

/-- The children, `malloc` (1092 to 1109). -/
def S1092 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1092 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X1109 k m i d0 j.1 j.2)

/-- Pushing the siblings (1109 to 1123). -/
def S1109 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1109 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X1123 k m i d0 j.1 j.2)

/-- The node (1123 to 1138). -/
def S1123 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1123 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) => X1138 k m i d0 j.1 j.2)

/-- The next height, the next layer, or the result (1138 to 1092, 782 or 1628). -/
def S1138 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1138 k m i d0 j.1 j.2)
    (fun m i d0 (j : Nat × Nat) st => X1092 k m i d0 j.1 (j.2 + 1) st ∨ X782 k m i d0 (j.1 + 1) st ∨ JS k m i d0 st)

/-- Freeing the hints' block if any, or the error (1233 to 1237 or 1628). -/
def S1233 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X1233 k m i d0)
    (fun m i d0 (_ : Unit) st => X1237 k m i d0 st ∨ JS k m i d0 st)

/-- The error (1237 to 1628). -/
def S1237 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X1237 k m i d0)
    (fun m i d0 (_ : Unit) => JS k m i d0)

/-- **The steps**. -/
structure Steps (k : Nat) : Prop where
  s42 : S42 k
  s520 : S520 k
  s527 : S527 k
  s531 : S531 k
  s536 : S536 k
  s540 : S540 k
  s544 : S544 k
  s549 : S549 k
  s557 : S557 k
  s562 : S562 k
  s565 : S565 k
  s624 : S624 k
  s628 : S628 k
  s634 : S634 k
  s635 : S635 k
  s641 : S641 k
  s654 : S654 k
  s678 : S678 k
  s682 : S682 k
  s704 : S704 k
  s720 : S720 k
  s740 : S740 k
  s761 : S761 k
  s775 : S775 k
  s782 : S782 k
  s790 : S790 k
  s831 : S831 k
  s835 : S835 k
  s839 : S839 k
  s843 : S843 k
  s847 : S847 k
  s851 : S851 k
  s858 : S858 k
  s861 : S861 k
  s895 : S895 k
  s917 : S917 k
  s938 : S938 k
  s959 : S959 k
  s974 : S974 k
  s1019 : S1019 k
  s1024 : S1024 k
  s1029 : S1029 k
  s1038 : S1038 k
  s1043 : S1043 k
  s1055 : S1055 k
  s1063 : S1063 k
  s1067 : S1067 k
  s1074 : S1074 k
  s1079 : S1079 k
  s1092 : S1092 k
  s1109 : S1109 k
  s1123 : S1123 k
  s1138 : S1138 k
  s1233 : S1233 k
  s1237 : S1237 k

/-- What a cut's step reaches: a cut of higher rank, or the store. -/
def Nx (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (p : Pt) (st : MachineState) : Prop :=
  (∃ p', rk p < rk p' ∧ rk p' < 40000 ∧ XAt k m i d0 p' st) ∨ JS k m i d0 st

theorem nx {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {p : Pt} (p' : Pt) {st : MachineState}
    (h : XAt k m i d0 p' st) (hr : rk p < rk p') (hb : rk p' < 40000) : Nx k m i d0 p st :=
  .inl ⟨p', hr, hb, h⟩

omit [AllocModel] [XHostV] in
theorem hL_le (l : Nat) : hL l ≤ 10 := by
  unfold hL
  split <;> omega

omit [AllocModel] [XHostV] in
theorem dgt_lt (e : List UInt8) (j : Nat) : dgt e j < 4 := Nat.mod_lt _ (by decide)

/-- **Each step raises the rank**. -/
theorem gen {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hp : PS m) {i : Nat} {d0 : DataMem} :
    ∀ (p : Pt) (st : MachineState), XAt k m i d0 p st → Eventually (stepX) (Nx k m i d0 p) st
  | .p520, st, h => Eventually.mono (hs.s520 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p527 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p527, st, h => Eventually.mono (hs.s527 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p531 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p531, st, h => Eventually.mono (hs.s531 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p536 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p536, st, h => Eventually.mono (hs.s536 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p540 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p540, st, h => Eventually.mono (hs.s540 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p544 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p544, st, h => Eventually.mono (hs.s544 m hpre hp i d0 () st h) fun _ h' => by
      exact nx (.p549 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p549 j, st, h => Eventually.mono (hs.s549 m hpre hp i d0 j st h) fun _ h' => by
      have := h.xj.lt
      exact nx (.p557 j) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p557 j, st, h => Eventually.mono (hs.s557 m hpre hp i d0 j st h) fun _ h' => by
      have := h.xj.lt
      exact nx (.p562 j) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p562 j, st, h => Eventually.mono (hs.s562 m hpre hp i d0 j st h) fun _ h' => by
      have := h.xj.lt
      exact nx (.p565 j) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p565 j, st, h => Eventually.mono (hs.s565 m hpre hp i d0 j st h) fun _ h' => by
      have := h.xj.lt
      rcases h' with h' | h'
      · exact nx (.p549 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx .p624 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p624, st, h => Eventually.mono (hs.s624 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p628 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p628, st, h => Eventually.mono (hs.s628 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p634 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p634, st, h => Eventually.mono (hs.s634 m hpre hp i d0 () st h) fun _ h' => by
      exact nx (.p635 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p635 c, st, h => Eventually.mono (hs.s635 m hpre hp i d0 c st h) fun _ h' => by
      have := h.lt
      exact nx (.p641 c) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p641 c, st, h => Eventually.mono (hs.s641 m hpre hp i d0 c st h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · exact nx (.p635 (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p654 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p654 c, st, h => Eventually.mono (hs.s654 m hpre hp i d0 c st h) fun _ h' => by
      have := h.ft.lt
      exact nx (.p678 c) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p678 c, st, h => Eventually.mono (hs.s678 m hpre hp i d0 c st h) fun _ h' => by
      have := h.ft.lt
      exact nx (.p682 c 1) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p682 c z, st, h => Eventually.mono (hs.s682 m hpre hp i d0 (c, z) st h) fun _ h' => by
      have := h.fz.ft.lt
      have := h.fz.hi
      exact nx (.p704 c z) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p704 c z, st, h => Eventually.mono (hs.s704 m hpre hp i d0 (c, z) st h) fun _ h' => by
      have := h.fz.ft.lt
      have := h.fz.hi
      exact nx (.p720 c z) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p720 c z, st, h => Eventually.mono (hs.s720 m hpre hp i d0 (c, z) st h) fun _ h' => by
      have := h.fz.ft.lt
      have := h.fz.hi
      exact nx (.p740 c z) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p740 c z, st, h => Eventually.mono (hs.s740 m hpre hp i d0 (c, z) st h) fun _ h' => by
      have := h.fz.ft.lt
      have := h.fz.hi
      rcases h' with h' | h' | h'
      · exact nx (.p682 c (z + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p654 (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx .p761 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p761, st, h => Eventually.mono (hs.s761 m hpre hp i d0 () st h) fun _ h' => by
      exact nx .p775 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p775, st, h => Eventually.mono (hs.s775 m hpre hp i d0 () st h) fun _ h' => by
      exact nx (.p782 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p782 l, st, h => Eventually.mono (hs.s782 m hpre hp i d0 l st h) fun _ h' => by
      have := h.lf.lt
      rcases h' with h' | h'
      · exact nx (.p831 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p790 l 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p790 l q, st, h => Eventually.mono (hs.s790 m hpre hp i d0 (l, q) st h) fun _ h' => by
      have := h.lf.lt
      have := h.lt
      rcases h' with h' | h'
      · exact nx (.p790 l (q + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p831 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p831 l, st, h => Eventually.mono (hs.s831 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p835 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p835 l, st, h => Eventually.mono (hs.s835 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p839 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p839 l, st, h => Eventually.mono (hs.s839 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p843 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p843 l, st, h => Eventually.mono (hs.s843 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p847 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p847 l, st, h => Eventually.mono (hs.s847 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p851 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p851 l, st, h => Eventually.mono (hs.s851 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p858 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p858 l, st, h => Eventually.mono (hs.s858 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      exact nx (.p861 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p861 l, st, h => Eventually.mono (hs.s861 m hpre hp i d0 l st h) fun _ h' => by
      have := h.ek.lf.lt
      rcases h' with h' | h'
      · exact nx (.p895 l 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx .p1233 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p895 l c, st, h => Eventually.mono (hs.s895 m hpre hp i d0 (l, c) st h) fun _ h' => by
      have := dgt_lt (enL m i l) c
      have := h.ck.lf.lt
      have := h.lt
      rcases h' with h' | h' | h'
      · exact nx (.p917 l c (dgt (enL m i l) c)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p895 l (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p959 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p917 l c f, st, h => Eventually.mono (hs.s917 m hpre hp i d0 (l, c, f) st h) fun _ h' => by
      have := h.cs.ck.lf.lt
      have := h.cs.lt
      have := h.cs.hi
      exact nx (.p938 l c f) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p938 l c f, st, h => Eventually.mono (hs.s938 m hpre hp i d0 (l, c, f) st h) fun _ h' => by
      have := h.cs.ck.lf.lt
      have := h.cs.lt
      have := h.cs.hi
      rcases h' with h' | h' | h'
      · exact nx (.p917 l c (f + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p895 l (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p959 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p959 l, st, h => Eventually.mono (hs.s959 m hpre hp i d0 l st h) fun _ h' => by
      have := h.lk.ck.lf.lt
      exact nx (.p974 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p974 l, st, h => Eventually.mono (hs.s974 m hpre hp i d0 l st h) fun _ h' => by
      have := h.lk.ck.lf.lt
      exact nx (.p1019 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1019 l, st, h => Eventually.mono (hs.s1019 m hpre hp i d0 l st h) fun _ h' => by
      have := h.pk.lf.lt
      exact nx (.p1024 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1024 l, st, h => Eventually.mono (hs.s1024 m hpre hp i d0 l st h) fun _ h' => by
      have := h.pk.lf.lt
      exact nx (.p1029 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1029 l, st, h => Eventually.mono (hs.s1029 m hpre hp i d0 l st h) fun _ h' => by
      have := h.pk.lf.lt
      exact nx (.p1038 l 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1038 l g, st, h => Eventually.mono (hs.s1038 m hpre hp i d0 (l, g) st h) fun _ h' => by
      have := h.gk.pk.lf.lt
      have := h.gk.lt
      exact nx (.p1043 l g) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1043 l g, st, h => Eventually.mono (hs.s1043 m hpre hp i d0 (l, g) st h) fun _ h' => by
      have := h.gk.pk.lf.lt
      have := h.gk.lt
      exact nx (.p1055 l g) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1055 l g, st, h => Eventually.mono (hs.s1055 m hpre hp i d0 (l, g) st h) fun _ h' => by
      have := h.gk.pk.lf.lt
      have := h.gk.lt
      rcases h' with h' | h'
      · exact nx (.p1038 l (g + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p1063 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1063 l, st, h => Eventually.mono (hs.s1063 m hpre hp i d0 l st h) fun _ h' => by
      have := h.pk.lf.lt
      exact nx (.p1067 l 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1067 l c, st, h => Eventually.mono (hs.s1067 m hpre hp i d0 (l, c) st h) fun _ h' => by
      have := h.lf.lt
      have := h.lt
      exact nx (.p1074 l c) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1074 l c, st, h => Eventually.mono (hs.s1074 m hpre hp i d0 (l, c) st h) fun _ h' => by
      have := h.lf.lt
      have := h.lt
      rcases h' with h' | h'
      · exact nx (.p1067 l (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p1079 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1079 l, st, h => Eventually.mono (hs.s1079 m hpre hp i d0 l st h) fun _ h' => by
      have := h.lf.lt
      exact nx (.p1092 l 1) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1092 l z, st, h => Eventually.mono (hs.s1092 m hpre hp i d0 (l, z) st h) fun _ h' => by
      have := h.tz.tk.lf.lt
      have := h.tz.hi
      have := hL_le l
      exact nx (.p1109 l z) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1109 l z, st, h => Eventually.mono (hs.s1109 m hpre hp i d0 (l, z) st h) fun _ h' => by
      have := h.tz.tk.lf.lt
      have := h.tz.hi
      have := hL_le l
      exact nx (.p1123 l z) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1123 l z, st, h => Eventually.mono (hs.s1123 m hpre hp i d0 (l, z) st h) fun _ h' => by
      have := h.tz.tk.lf.lt
      have := h.tz.hi
      have := hL_le l
      exact nx (.p1138 l z) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1138 l z, st, h => Eventually.mono (hs.s1138 m hpre hp i d0 (l, z) st h) fun _ h' => by
      have := h.tz.tk.lf.lt
      have := h.tz.hi
      have := hL_le l
      rcases h' with h' | h' | h'
      · exact nx (.p1092 l (z + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p782 (l + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact .inr h'
  | .p1233, st, h => Eventually.mono (hs.s1233 m hpre hp i d0 () st h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1237 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact .inr h'
  | .p1237, st, h => Eventually.mono (hs.s1237 m hpre hp i d0 () st h) fun _ h' => by
      exact .inr h'


/-- **The branch**: from the head, a leanSPHINCS slot's result at the store. -/
theorem sbranch {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hx : PX m) (hp : PS m) {i : Nat}
    (hi : nC m + nX m ≤ i) {st : MachineState} (hH : AtH k m i st) :
    Eventually (stepX) (JS k m i st.data.dmem) st := by
  refine Eventually.bind (hs.s42 m hpre hx hp i st hi hH) fun st1 h1 => ?_
  have hl : ∀ {n : Nat} {s : MachineState},
      (∃ p, n = 40000 - rk p ∧ rk p < 40000 ∧ XAt k m i st.data.dmem p s) →
      Eventually (stepX) (JS k m i st.data.dmem) s :=
    Sym.loop (fun n s => ∃ p, n = 40000 - rk p ∧ rk p < 40000 ∧ XAt k m i st.data.dmem p s)
      (fun _ s ⟨p, hn, hb, hp'⟩ => Eventually.mono (gen hs hpre hp p s hp') fun _ h' =>
        h'.elim (fun ⟨p', hr, hb', hp''⟩ => .inr ⟨_, by omega, p', rfl, hb', hp''⟩) .inl)
  exact hl ⟨.p520, rfl, by simp only [rk]; omega, h1⟩

/-- The store with `RVs` is the store with `RVg`, in a leanSPHINCS slot. -/
theorem atJ_g {k : Nat} {RVc : SlotV} {BLc : SlotB} {m : MachineData} {i : Nat} {d0 : DataMem}
    {st : MachineState} (hi : nC m + nX m ≤ i) (h : JS k m i d0 st) :
    AtJ k m (RVg RVc RVs) (BLg BLc BLs) i d0 st := by
  obtain ⟨pc, r12, r13, rbp, rsp, cf, cst, c1176, fr, kp, lv, val, blk⟩ := h
  exact ⟨pc, r12, r13, rbp, rsp, cf, cst, c1176, fr, kp, lv, by rw [rvg_s hi]; exact val,
    by rw [blg_s hi]; exact blk⟩

/-- **`SphOk` from the steps**, for the slots' meaning `RVg` with `RVs` and the precondition `Pg` with `PS`. -/
theorem sphOk_of {k : Nat} (hs : Steps k) {Pc : MachineData → Prop} {RVc : SlotV} {BLc : SlotB} :
    SphOk k (Pg Pc PS) (RVg RVc RVs) (BLg BLc BLs) := fun _ hpre hP _ _ hi hH =>
  Eventually.mono (sbranch hs hpre hP.2.1 hP.2.2 hi hH) fun _ h => atJ_g hi h

end

end

end X86.Pilot.NewCall0SComp
