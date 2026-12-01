module

public import X86.Pilot.FmNewDefs
public import X86.Code.F.Rustc_rust_alloc_f38707ec

/-!
# `leaf::Formula::new`, the interface

The loop's head at 53 before turn `i` (`At53`) and the exit at 70 (`At70`), both over `Inv`: the vector at frame 48
and the constant at frame 32 after `i` coordinates (`accN`), the block fresh, every byte outside the stack, the registry
and bytes not data memory kept. One Prop per step: the entry (`EntryOk`), a turn (`TurnN`), the exit (`ExitOk`);
`spec` composes them by `Sym.loop`.
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)
open X86.Pilot.StackOpenDefs (at')
open X86.Code.F.New_180f7a81 (code)

@[expose] public section

section
variable [XHostV] [AllocModel] (K : Nat) (b : Blk)

/-- The loop's trip count, `min(len, alpha.len())`. -/
def nOf (m : MachineData) : Nat := min b.coords.length (alN m)

/-- The terms and constant after the first `i` coordinates. -/
noncomputable def accN (m : MachineData) (i : Nat) : List (Tm × V) × V :=
  ((b.coords.zip (alOf m)).take i).foldl (fun acc cw => FmAdd.fA (FmAdd.gpw m) (pubOf m) cw.2 cw.1 acc)
    ([], betaOf m)

/-- The coordinates' pointer. -/
def cptr (m : MachineData) : BitVec 64 := ptrAt m.dmem (at' (blkP m) 16)

/-- The caller's words: the pushes, the return address. -/
def wsP (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m .rbx), (88, reg m .r12), (96, reg m .r13), (104, reg m .r14), (112, reg m .r15), (120, reg m .rbp),
    (128, word m.dmem (rspOf m))]

/-- The loop's words: `block`, `offset`, `out`, the caller's. -/
def wsN (m : MachineData) : List (Nat × BitVec 64) := (16, blkP m) :: (24, reg m .rdx) :: (72, outOf m) :: wsP m

/-- **The vector and the constant after `i` coordinates**, against the entry. -/
structure Inv (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  vec : VecAt d (F m + BitVec.ofNat 64 48) 40
  kinds : FmAdd.KindsOk d (ptrAt d (F m + BitVec.ofNat 64 48)) (lenAt d (F m + BitVec.ofNat 64 48))
  ents : FmAdd.ents d (ptrAt d (F m + BitVec.ofNat 64 48)) (lenAt d (F m + BitVec.ofNat 64 48)) = (accN b m i).1
  k : FmAdd.kAt d (F m + BitVec.ofNat 64 32) = (accN b m i).2
  grown : FmAdd.Grown m.dmem d 0 0 (ptrAt d (F m + BitVec.ofNat 64 48)) (blkAt d (F m + BitVec.ofNat 64 48) 40)
  fr : SameOutside m.dmem d fun q => InRange (W K m) (stack + K) q ∨ InRange base size q ∨ m.dmem.get? q = none
  kept : Kept m.dmem d
  fit : lenAt d (F m + BitVec.ofNat 64 48) + FmAdd.cntL (b.coords.drop i) ≤ 2 ^ 56

/-- **The loop's head** before turn `i`. -/
structure At53 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  lt : i < nOf b m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 (16 * i)
  r14 : reg st.data .r14 = cptr m + BitVec.ofNat 64 (32 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * nOf b m)
  r13 : reg st.data .r13 = alP m
  r15 : reg st.data .r15 = F m + BitVec.ofNat 64 48
  rbx : reg st.data .rbx = F m + BitVec.ofNat 64 32
  words : WordsAt st.data.dmem (F m) (wsN m)
  df : st.data.df = m.df
  inv : Inv K b m i st.data.dmem

/-- **The exit**, after the loop. -/
structure At70 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 70)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = FieldPowers.lo (accN b m (nOf b m)).2
  rbx : reg st.data .rbx = FieldPowers.hi (accN b m (nOf b m)).2
  r15 : reg st.data .r15 = outOf m
  rdx : reg st.data .rdx = reg m .rdx
  rsi : reg st.data .rsi = blkP m
  words : WordsAt st.data.dmem (F m) (wsP m)
  df : st.data.df = m.df
  inv : Inv K b m (nOf b m) st.data.dmem

/-- The callees' contracts. -/
structure Calls : Prop where
  alloc : Spec (Labels.label allocL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)
  add : Spec (Labels.label addL) FmAdd.Pre FmAdd.Post

def EntryOk (k : Nat) : Prop := Placed code k → Calls → ∀ m, Pre K b m →
  Eventually stepX (fun st => At53 K b k m 0 st ∨ At70 K b k m st) ⟨m, Host.addrOf k⟩

def TurnN (k : Nat) : Prop := Placed code k → Calls → ∀ m, Pre K b m → ∀ i st, At53 K b k m i st →
  Eventually stepX (fun st' => At53 K b k m (i + 1) st' ∨ At70 K b k m st') st

def ExitOk (k : Nat) : Prop := Placed code k → ∀ m, Pre K b m → ∀ st, At70 K b k m st →
  Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post K b m st'.data) st

/-- The steps. -/
structure Steps (k : Nat) : Prop where
  entry : EntryOk K b k
  turn : TurnN K b k
  exit : ExitOk K b k

/-- **The contract** from the steps. -/
theorem spec {k : Nat} (hp : Placed code k) (hc : Calls) (hs : Steps K b k) :
    Spec (Host.addrOf k) (Pre K b) (Post K b) := by
  intro m hpre
  refine Eventually.bind (hs.entry hp hc m hpre) fun st h => ?_
  rcases h with h53 | h70
  · refine Eventually.bind (Sym.loop (Q := At70 K b k m)
      (fun n st => ∃ i, n = nOf b m - i ∧ At53 K b k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (hs.turn hp hc m hpre i st hH) fun _ h => h.elim
        (fun hH' => .inr ⟨nOf b m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩) .inl)
      ⟨0, rfl, h53⟩) fun st' h => hs.exit hp m hpre st' h
  · exact hs.exit hp m hpre st h70

end

end

end X86.Pilot.FmNew
