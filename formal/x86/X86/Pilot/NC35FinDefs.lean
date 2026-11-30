module

public import X86.Pilot.NC35Body

/-!
# `Terms::project`'s pool task (`New_call_35`): `finish`'s cuts

`FinishOk` (600 to 852) through the cuts of `finish` and the frees: back from `from_elem` (`A612`), the claims' outer
and inner heads (`C633`, `C649`) and their end (`C702`), the rings' head (`C724`), the reductions' head (`C735`), back
from the slices' copy (`C760`), the transposition's heads (`C775`, `C782`), back from its copy (`C809`), the ring's
row loop (`C818`), the vector's move (`C835`). What every cut keeps is `FB`: the body's invariant (`Body`), the frame
words `finish` stored (`ftb`), the model's state after `end_run` in memory (`fS`), the row's block from `from_elem`.

The model's partial states: the claims' row after patterns `< p` (`rowP`), then claims `< i` of pattern `p` (`rowPI`);
the rings' row after rings `< b` (`rowRB`) and ring `b`'s first `w` terms (`ringA`); `transpose_s_hat`'s table after
slices `< n` (`tT`), and inside slice `n` with the bits `x` left (`tX`).
-/

namespace X86.Pilot.NC35FinDefs

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body

@[expose] public section

section
variable [Host]

/-! ## The model's partial states -/

/-- `finish`'s state: `end_run` after every block. -/
def fS (m : MachineData) (t : Nat) : PSt := (psAt m t (bL m t)).endRuns m

/-- Claim `i` of pattern `p` in `finish`'s claims loop. -/
def clStep (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p : Nat) (row : Nat → BitVec 64) (i : Nat) :
    Nat → BitVec 64 :=
  let c := pcl m p i
  let rs := max (cS m c) (bS m t)
  let re := min (cE m c) (bE m t)
  if rs < re then
    upd2 row c fun cc => dotW (word128 m.dmem FieldMul.tableAddr) (fun a => ew m (gamP m c) (16 * rs + 8 * a))
      (fun a => q (2 * (p * bL m t + (rs - bS m t)) + a)) (re - rs) cc
  else row

/-- The claims' row after the patterns `< p`. -/
def rowP (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p : Nat) : Nat → BitVec 64 :=
  (List.range p).foldl (fun row p => (List.range (pcN m p)).foldl (clStep m t q p) row) (fun _ => 0)

/-- The claims' row after the patterns `< p`, then pattern `p`'s claims `< i`. -/
def rowPI (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p i : Nat) : Nat → BitVec 64 :=
  (List.range i).foldl (clStep m t q p) (rowP m t q p)

theorem rowClaims_eq (m : MachineData) (t : Nat) (q : Nat → BitVec 64) :
    rowClaims m t q = rowP m t q (paN m) := rfl

theorem rowP_zero (m : MachineData) (t : Nat) (q : Nat → BitVec 64) : rowP m t q 0 = fun _ => 0 := rfl

theorem rowPI_zero (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p : Nat) :
    rowPI m t q p 0 = rowP m t q p := rfl

theorem rowP_succ (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p : Nat) :
    rowP m t q (p + 1) = rowPI m t q p (pcN m p) := by
  simp only [rowP, rowPI, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rowPI_succ (m : MachineData) (t : Nat) (q : Nat → BitVec 64) (p i : Nat) :
    rowPI m t q p (i + 1) = clStep m t q p (rowPI m t q p i) i := by
  simp only [rowPI, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Ring `b`'s first `w` terms (from `first`, inside the row of `n_terms`) written in the row: the low limb
`transpose_s_hat`'s word, the high limb zero. -/
def ringA (m : MachineData) (R : Run) (b w : Nat) (row : Nat → BitVec 64) (a : Nat) : BitVec 64 :=
  if fst m b ≤ a / 2 ∧ a / 2 < fst m b + w ∧ a / 2 < nT m then
    (if a % 2 = 0 then sHat R (a / 2 - fst m b) else 0)
  else row a

/-- The rings' row after the rings `< b`. -/
def rowRB (m : MachineData) (runs : Nat → Run) (b : Nat) (row : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range b).foldl (fun row b => ringA m (runs b) b 128 row) row

omit [Host] in
theorem rowRings_eq (m : MachineData) (runs : Nat → Run) (row : Nat → BitVec 64) :
    rowRings m runs row = rowRB m runs (rgN m) row := rfl

omit [Host] in
theorem rowRB_succ (m : MachineData) (runs : Nat → Run) (b : Nat) (row : Nat → BitVec 64) :
    rowRB m runs (b + 1) row = ringA m (runs b) b 128 (rowRB m runs b row) := by
  simp only [rowRB, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Bit `w` (`w < 128`) of slice `n`. -/
def sbit (R : Run) (n w : Nat) : Bool := (slice R n (w / 64)).getLsbD (w % 64)

/-- `transpose_s_hat`'s word `w` after the slices `< n`. -/
def tT (R : Run) (n w : Nat) : BitVec 64 := BitVec.ofNat 64 (bsum (fun n' => sbit R n' w) n)

omit [Host] in
theorem sHat_eq (R : Run) (w : Nat) : sHat R w = tT R 64 w := rfl

/-- Bit `w` of the 128-bit value `lo`, `hi`. -/
def xbit (lo hi : BitVec 64) (w : Nat) : Bool := (if w < 64 then lo else hi).getLsbD (w % 64)

/-- The table inside slice `n`, the bits `lo`, `hi` left: slice `n`'s bits already taken set at bit `n`. -/
def tX (R : Run) (n : Nat) (lo hi : BitVec 64) (w : Nat) : BitVec 64 :=
  tT R n w ||| (if sbit R n w && !xbit lo hi w then BitVec.ofNat 64 (2 ^ n) else 0)

end

/-! ## What every cut keeps -/

/-- The frame words `finish` adds: the row's `Vec` (192, 200, 208, `from_elem`'s), `q`'s and the runs' capacities
(448, 480). -/
def ftb (m : MachineData) (A : Alc) (rc rp : BitVec 64) : List (Nat × BitVec 64) :=
  [(192, rc), (200, rp), (208, nTW m), (448, A.qc), (480, ew m (tmP m) 64)]

/-- The row's words `row` (two per `F128`). -/
def RowAt (m : MachineData) (d : DataMem) (rp : BitVec 64) (row : Nat → BitVec 64) : Prop :=
  ∀ a < 2 * nT m, word d (rp + BitVec.ofNat 64 (8 * a)) = row a

section
variable [Host] [AllocModel]

/-- **What every cut of `finish` keeps**: the body's invariant, `finish`'s frame words, the model's state after
`end_run`, the row's block (capacity at least `n_terms`, fresh at `d0` when nonzero, apart from `q`'s and the runs'). -/
structure FB (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (st : MachineState) :
    Prop where
  bd : Body m t d0 A st
  ws : WordsAt st.data.dmem (G m) (ftb m A rc rp)
  ps : PsMem m t st.data.dmem A (fS m t)
  rcap : nT m ≤ rc.toNat
  r63 : rc.toNat * 16 < 2 ^ 63
  rb : rc ≠ 0 → NB d0 st.data.dmem rp (16 * rc.toNat)
  rq : rc ≠ 0 → A.qc ≠ 0 → Apart rp (16 * rc.toNat) A.qp (16 * A.qc.toNat)
  rr : rc ≠ 0 → rgN m ≠ 0 → Apart rp (16 * rc.toNat) A.rp (3136 * rgN m)

/-! ## The cuts -/

/-- **Back from `from_elem`** (612): RBX `&Terms`, the row zero. -/
structure A612 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 612)
  fb : FB m t d0 A rc rp st
  rbx : st.data.regs.get64 .rbx = tmP m
  row : RowAt m st.data.dmem rp fun _ => 0

/-- The claims loop's frame words: the row's pointer and length, the patterns and their count. -/
def tbC (m : MachineData) (rp : BitVec 64) : List (Nat × BitVec 64) :=
  [(224, rp), (128, nTW m), (416, paP m), (512, BitVec.ofNat 64 (paN m))]

/-- **The claims' outer head** (633) at pattern `p`. -/
structure C633 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (p : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 633)
  fb : FB m t d0 A rc rp st
  lt : p < paN m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 p
  r8 : st.data.regs.get64 .r8 = tmP m
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t)
  wc : WordsAt st.data.dmem (G m) (tbC m rp)
  row : RowAt m st.data.dmem rp (rowP m t (fS m t).q p)

/-- **The claims' inner head** (649) at claim `i` of pattern `p`: R13 the pattern's claims, R14 `8 i`, RBX their
end; frame 96 `q`'s chunk of the pattern, 256 `p`. -/
structure C649 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (p i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 649)
  fb : FB m t d0 A rc rp st
  lt : p < paN m
  ilt : i < pcN m p
  r8 : st.data.regs.get64 .r8 = tmP m
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t)
  r13 : st.data.regs.get64 .r13 = pcP m p
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * i)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p)
  wc : WordsAt st.data.dmem (G m) (tbC m rp)
  wp : WordsAt st.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)]
  row : RowAt m st.data.dmem rp (rowPI m t (fS m t).q p i)

/-- **The claims done** (702): R8 `&Terms`. -/
structure C702 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 702)
  fb : FB m t d0 A rc rp st
  r8 : st.data.regs.get64 .r8 = tmP m
  row : RowAt m st.data.dmem rp (rowClaims m t (fS m t).q)

/-- The rings loop's frame words: the row's length, end and pointer, the rings. -/
def tbR (m : MachineData) (rp : BitVec 64) : List (Nat × BitVec 64) :=
  [(224, nTW m), (256, rp + BitVec.ofNat 64 (16 * nT m)), (416, rp), (128, rgP m)]

/-- The rings' row after the rings `< b`. -/
def rowR (m : MachineData) (t b : Nat) : Nat → BitVec 64 := rowRB m (fS m t).run b (rowClaims m t (fS m t).q)

/-- **The rings' head** (724) at ring `b`: RDI the runs, R13 frame 4768. -/
structure C724 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 724)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 b
  rdi : st.data.regs.get64 .rdi = A.rp
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  wr : WordsAt st.data.dmem (G m) (tbR m rp)
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- Ring `b`'s run in `finish`. -/
def rnB (m : MachineData) (t b : Nat) : Run := (fS m t).run b

/-- **The reductions' head** (735) at sum `j` of ring `b`: the run's sums copied at frame 1696, the slices `< 8 j`
at 3744; R12 `128 j`, RSI sum `j`'s copy. -/
structure C735 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 735)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  jlt : j < 8
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * j)
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 (1696 + 256 * j)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 b) :: tbR m rp)
  cp : ∀ i < 256, fwd m st.data.dmem (1696 + 8 * i) = (rnB m t b).sig i
  sl : ∀ n < 8 * j, ∀ c < 2, fwd m st.data.dmem (3744 + 16 * n + 8 * c) = slice (rnB m t b) n c
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- **Back from the slices' copy** (760): the 64 slices at frame 4768; RBX `b`, R14 `88 b`, R13 frame 3744. -/
structure C760 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 760)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 b
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (88 * b)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 3744
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 b) :: tbR m rp)
  sl : ∀ n < 64, ∀ c < 2, fwd m st.data.dmem (4768 + 16 * n + 8 * c) = slice (rnB m t b) n c
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- **The transposition's head** (775) at slice `n` of ring `b`: the table at frame 3744 after the slices `< n`; RAX
`n`, RCX `16 n`, R10 1, R12 `first`, R14 the row's length. -/
structure C775 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b n : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 775)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  nlt : n < 64
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 n
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (16 * n)
  r10 : st.data.regs.get64 .r10 = 1
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (fst m b)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  r14 : st.data.regs.get64 .r14 = nTW m
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 (b + 1)) :: tbR m rp)
  sl : ∀ n < 64, ∀ c < 2, fwd m st.data.dmem (4768 + 16 * n + 8 * c) = slice (rnB m t b) n c
  tb : ∀ w < 128, fwd m st.data.dmem (3744 + 8 * w) = tT (rnB m t b) n w
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- **The transposition's inner head** (782) in slice `n`, the bits `lo`, `hi` left (nonzero, slice `n`'s): RDX, RSI
the bits, RDI `1 << n`. -/
structure C782 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b n : Nat)
    (lo hi : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 782)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  nlt : n < 64
  ne : lo ≠ 0 ∨ hi ≠ 0
  sub : ∀ w < 128, xbit lo hi w = true → sbit (rnB m t b) n w = true
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 n
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (16 * n)
  rdx : st.data.regs.get64 .rdx = lo
  rsi : st.data.regs.get64 .rsi = hi
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (2 ^ n)
  r10 : st.data.regs.get64 .r10 = 1
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (fst m b)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  r14 : st.data.regs.get64 .r14 = nTW m
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 (b + 1)) :: tbR m rp)
  sl : ∀ n < 64, ∀ c < 2, fwd m st.data.dmem (4768 + 16 * n + 8 * c) = slice (rnB m t b) n c
  tb : ∀ w < 128, fwd m st.data.dmem (3744 + 8 * w) = tX (rnB m t b) n lo hi w
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- **Back from the table's copy** (809): `transpose_s_hat`'s words at frame 1728; R12 `first`, R14 the row's
length. -/
structure C809 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 809)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (fst m b)
  r14 : st.data.regs.get64 .r14 = nTW m
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 (b + 1)) :: tbR m rp)
  tb : ∀ w < 128, fwd m st.data.dmem (1728 + 8 * w) = sHat (rnB m t b) w
  row : RowAt m st.data.dmem rp (rowR m t b)

/-- **The ring's row loop** (818) at term `w`: RAX `8 w`, R12 the ring's first term's address, RSI the row's end. -/
structure C818 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (b w : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 818)
  fb : FB m t d0 A rc rp st
  lt : b < rgN m
  wlt : w ≤ 128
  ft : fst m b + w < nT m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (8 * w)
  r12 : st.data.regs.get64 .r12 = rp + BitVec.ofNat 64 (16 * fst m b)
  rsi : st.data.regs.get64 .rsi = rp + BitVec.ofNat 64 (16 * nT m)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768
  wr : WordsAt st.data.dmem (G m) ((96, BitVec.ofNat 64 (b + 1)) :: tbR m rp)
  tb : ∀ w < 128, fwd m st.data.dmem (1728 + 8 * w) = sHat (rnB m t b) w
  row : RowAt m st.data.dmem rp (ringA m (rnB m t b) b w (rowR m t b))

/-- **The row done** (835): `finish()`'s row. -/
structure C835 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 835)
  fb : FB m t d0 A rc rp st
  row : RowAt m st.data.dmem rp (V35 m t)
  /-- The runs' pointer, for the free at 851. -/
  rdi : st.data.regs.get64 .rdi = A.rp

/-! ## The steps -/

/-- `end_run` and `from_elem` (600 to 612). -/
def S600 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A st, At600 k m t d0 A st →
    Eventually (step1 Host.exe) (fun st' => ∃ rc rp, A612 k m t d0 A rc rp st') st

/-- To the claims (612 to 633 or 702). -/
def S612 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp st, A612 k m t d0 A rc rp st →
    Eventually (step1 Host.exe) (fun st' => C633 k m t d0 A rc rp 0 st' ∨ C702 k m t d0 A rc rp st') st

/-- A pattern's head (633 to 649, 633 or 702). -/
def S633 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp p st, C633 k m t d0 A rc rp p st →
    Eventually (step1 Host.exe) (fun st' => C649 k m t d0 A rc rp p 0 st' ∨ C633 k m t d0 A rc rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st

/-- A claim (649 to 649, 633 or 702), `dot` if its range meets the task's. -/
def S649 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp p i st, C649 k m t d0 A rc rp p i st →
    Eventually (step1 Host.exe) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨
      C633 k m t d0 A rc rp (p + 1) st' ∨ C702 k m t d0 A rc rp st') st

/-- To the rings (702 to 724 or 835). -/
def S702 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp st, C702 k m t d0 A rc rp st →
    Eventually (step1 Host.exe) (fun st' => C724 k m t d0 A rc rp 0 st' ∨ C835 k m t d0 A rc rp st') st

/-- A ring's sums copied (724 to 735). -/
def S724 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b st, C724 k m t d0 A rc rp b st →
    Eventually (step1 Host.exe) (C735 k m t d0 A rc rp b 0) st

/-- A sum reduced (735 to 735 or, past the last, the slices copied, 760). -/
def S735 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b j st, C735 k m t d0 A rc rp b j st →
    Eventually (step1 Host.exe) (fun st' => C735 k m t d0 A rc rp b (j + 1) st' ∨ C760 k m t d0 A rc rp b st') st

/-- The table zeroed (760 to 775). -/
def S760 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b st, C760 k m t d0 A rc rp b st →
    Eventually (step1 Host.exe) (C775 k m t d0 A rc rp b 0) st

/-- A slice's head (775 to 782, 775 or, past the last, the table copied, 809). -/
def S775 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b n st, C775 k m t d0 A rc rp b n st →
    Eventually (step1 Host.exe) (fun st' => (∃ lo hi, C782 k m t d0 A rc rp b n lo hi st') ∨
      C775 k m t d0 A rc rp b (n + 1) st' ∨ C809 k m t d0 A rc rp b st') st

/-- A slice's bit (782 to 782 with fewer bits, 775 or 809). -/
def S782 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b n lo hi st, C782 k m t d0 A rc rp b n lo hi st →
    Eventually (step1 Host.exe) (fun st' => (∃ lo' hi', (hi'.toNat * 2 ^ 64 + lo'.toNat <
      hi.toNat * 2 ^ 64 + lo.toNat) ∧ C782 k m t d0 A rc rp b n lo' hi' st') ∨
      C775 k m t d0 A rc rp b (n + 1) st' ∨ C809 k m t d0 A rc rp b st') st

/-- To the ring's row loop (809 to 818, or with no term in the row, 724 or 835). -/
def S809 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b st, C809 k m t d0 A rc rp b st →
    Eventually (step1 Host.exe) (fun st' => C818 k m t d0 A rc rp b 0 st' ∨ C724 k m t d0 A rc rp (b + 1) st' ∨
      C835 k m t d0 A rc rp st') st

/-- A term of the ring (818 to 818, 724 or 835). -/
def S818 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b w st, C818 k m t d0 A rc rp b w st →
    Eventually (step1 Host.exe) (fun st' => C818 k m t d0 A rc rp b (w + 1) st' ∨
      C724 k m t d0 A rc rp (b + 1) st' ∨ C835 k m t d0 A rc rp st') st

/-- The vector moved and the frees (835 to 852). -/
def S835 (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp st, C835 k m t d0 A rc rp st →
    Eventually (step1 Host.exe) (At852 k m V35 t d0) st

end

end

end X86.Pilot.NC35FinDefs
