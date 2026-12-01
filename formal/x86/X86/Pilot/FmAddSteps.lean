module

public import X86.Pilot.FmAddDefs
public import X86.Pilot.ReduceMap
public import X86.Pilot.GrowNNOne
public import X86.Cfg.Rec
public import X86.Code.F.Try_map_d5110cf3
public import X86.Code.F.Grow_one_313e1134

/-!
# `leaf::Formula::add`, the interface

The function's points: a term arm's term and weight ready at 105 (`At105`), `Sum`'s loop head at 164 (`Head`). One
Prop per step: `Const`'s whole run (`ConstOk`), a term arm to 105 (`TermOk`), the push from 105 (`PushOk`), `Sum`'s
entry (`SumOk`) and a turn (`TurnOk`, given the contract at a smaller depth). `spec` composes them by `Spec.rec_placed`
on the depth.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.LeafBalanceModel (Tm pushT mulBase)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

def tmL : Label := X86.Code.F.Try_map_d5110cf3.sym
def groL : Label := X86.Code.F.Grow_one_313e1134.sym

/-! ## Term arms -/

/-- A coordinate a term arm handles (tags 1 to 5). -/
def IsTerm : Coord → Prop
  | .col _ | .gcol _ _ | .prod _ _ _ | .index | .pub _ => True
  | _ => False

/-- The term an arm pushes. -/
def termOf (pub : Nat) : Coord → Tm
  | .col i | .gcol i _ => .col i.toNat
  | .prod i j _ => .prod i.toNat j.toNat
  | .pub s => .col (pub + s.toNat)
  | _ => .index

/-- `g_pow`'s exponent. -/
def expOf : Coord → Nat
  | .gcol _ k | .prod _ _ k => k.toNat
  | _ => 0

theorem fA_term (g : Nat → BitVec 64) (pub : Nat) (w : V) {c : Coord} (hc : IsTerm c) (ts : List (Tm × V)) (kv : V) :
    fA g pub w c (ts, kv) = (pushT (termOf pub c) (mulBase w (g (expOf c))) ts, kv) := by
  cases c <;> first | rfl | exact absurd hc id

/-! ## The points -/

section
variable [XHostV] [AllocModel]

/-- The entry's terms. -/
def ts0 (m : MachineData) : List (Tm × V) := ents m.dmem (ptrM m) (lenM m)
def kv0 (m : MachineData) : V := kAt m.dmem (kP m)

/-- **At 105**: term `t` with weight `u` ready to push. The weight's words at frame 64 and 72 (R15 points there), the
merge flag at 24 (one for a `Prod`), the kind at 32, `j` at 40, `i` in R14; the vector and constant the entry's. -/
structure At105 (k : Nat) (m : MachineData) (t : Tm) (u : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 105)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  r15 : reg st.data .r15 = B m + BitVec.ofNat 64 64
  rbx : reg st.data .rbx = vOf m
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  lo : word st.data.dmem (B m + BitVec.ofNat 64 64) = FieldPowers.lo u
  hi : word st.data.dmem (B m + BitVec.ofNat 64 72) = FieldPowers.hi u
  kind : (word st.data.dmem (B m + BitVec.ofNat 64 32)).toNat < 3
  flag : word st.data.dmem (B m + BitVec.ofNat 64 24) =
    if word st.data.dmem (B m + BitVec.ofNat 64 32) = 1 then 1 else 0
  tm : tmOf (word st.data.dmem (B m + BitVec.ofNat 64 32)) (reg st.data .r14)
    (word st.data.dmem (B m + BitVec.ofNat 64 40)) = t
  mid : Mid m st.data.dmem 1 (ts0 m) (kv0 m)

/-- `Sum(cs)` at the entry, its elements at `q`. -/
structure SumAt (m : MachineData) (q : BitVec 64) (cs : List Coord) : Prop where
  c : cOf m = .sum cs
  hq : word m.dmem (cP m + BitVec.ofNat 64 16) = q
  lt : cs.length < 2 ^ 59
  nw : NoWrap q (32 * cs.length)
  ro : ∀ i < 32 * cs.length, Rt m (q + BitVec.ofNat 64 i)
  els : ∀ i (h : i < cs.length), CoordAt m.dmem (Rt m) (q + BitVec.ofNat 64 (32 * i)) cs[i]

/-- The terms and constant after `cs`' first `j` coordinates. -/
noncomputable def accJ (m : MachineData) (cs : List Coord) (j : Nat) : List (Tm × V) × V :=
  fAL (gpw m) (pubOf m).toNat (wOf m) (cs.take j) (ts0 m, kv0 m)

/-- **`Sum`'s loop head** before turn `j`: element `j` at RDI, `32 (len - j)` in RBP, the arguments kept (`w`'s words
in RCX and RAX, the constant in R9, `public` in R15, the header in RBX). -/
structure Head (k : Nat) (m : MachineData) (q : BitVec 64) (cs : List Coord) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 164)
  lt : j < cs.length
  rdi : reg st.data .rdi = q + BitVec.ofNat 64 (32 * j)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (32 * (cs.length - j))
  rax : reg st.data .rax = hiOf m
  rcx : reg st.data .rcx = loOf m
  r9 : reg st.data .r9 = kP m
  r15 : reg st.data .r15 = pubOf m
  rbx : reg st.data .rbx = vOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mid : Mid m st.data.dmem (cntL (cs.drop j)) (accJ m cs j).1 (accJ m cs j).2

end

/-! ## The steps -/

section
variable [XHostV] [AllocModel] (k : Nat)

/-- The callees' contracts. -/
structure Calls : Prop where
  gp : Spec (Labels.label gpowL) GPow.Pre GPow.Post
  tm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post
  gro : Spec (Labels.label groL) (GrowOne.PreNN 8 40) (GrowOne.Post 8 40)

def ConstOk : Prop := Placed code k → Calls → ∀ m, Pre m → ∀ v, cOf m = .const v →
  Eventually stepX (RetR m (res m)) ⟨m, Host.addrOf k⟩

def TermOk : Prop := Placed code k → Calls → ∀ m, Pre m → IsTerm (cOf m) →
  Eventually stepX (At105 k m (termOf (pubOf m).toNat (cOf m)) (mulBase (wOf m) (gpw m (expOf (cOf m)))))
    ⟨m, Host.addrOf k⟩

def PushOk : Prop := Placed code k → Calls → ∀ m, Pre m → ∀ t u st, At105 k m t u st →
  Eventually stepX (RetR m (pushT t u (ts0 m), kv0 m)) st

def SumOk : Prop := Placed code k → Calls → ∀ m, Pre m → ∀ cs, cOf m = .sum cs →
  Eventually stepX (fun st => (cs = [] ∧ RetR m (res m) st) ∨ ∃ q, SumAt m q cs ∧ Head k m q cs 0 st)
    ⟨m, Host.addrOf k⟩

def TurnOk : Prop := Placed code k → Calls → ∀ m, Pre m →
  Spec (Labels.label selfL) (fun m' => Pre m' ∧ dOf m' < dOf m) Post → ∀ q cs j st, SumAt m q cs →
    Head k m q cs j st → Eventually stepX (fun st' => Head k m q cs (j + 1) st' ∨ RetR m (res m) st') st

/-- The steps. -/
structure Steps : Prop where
  const : ConstOk k
  term : TermOk k
  push : PushOk k
  sum : SumOk k
  turn : TurnOk k

end

/-! ## The composition -/

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem entry_at : code[0]? = some (.label selfL) := rfl

theorem post_of {m : MachineData} {st : MachineState} (h : RetR m (res m) st) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The contract** from the steps: placed anywhere, given the callees' contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hc : Calls) (hs : Steps k) : Spec (Host.addrOf k) Pre Post := by
  refine Spec.rec_placed hp entry_at dOf fun n hself m ⟨hpre, hn⟩ => ?_
  subst hn
  have hcases : (∃ v, cOf m = .const v) ∨ IsTerm (cOf m) ∨ ∃ cs, cOf m = .sum cs := by
    cases cOf m with
    | const v => exact .inl ⟨v, rfl⟩
    | sum cs => exact .inr (.inr ⟨cs, rfl⟩)
    | _ => exact .inr (.inl trivial)
  rcases hcases with ⟨v, hv⟩ | ht | ⟨cs, hcs⟩
  · exact Eventually.mono (hs.const hp hc m hpre v hv) fun _ h => post_of h
  · refine Eventually.bind (hs.term hp hc m hpre ht) fun st hA => ?_
    refine Eventually.mono (hs.push hp hc m hpre _ _ st hA) fun _ h => post_of ?_
    have e : res m = (pushT (termOf (pubOf m).toNat (cOf m)) (mulBase (wOf m) (gpw m (expOf (cOf m)))) (ts0 m),
        kv0 m) := fA_term _ _ _ ht _ _
    rw [e]
    exact h
  · refine Eventually.bind (hs.sum hp hc m hpre cs hcs) fun st h => ?_
    rcases h with ⟨-, hr⟩ | ⟨q, hq, hH⟩
    · exact .done _ (post_of hr)
    · refine Eventually.mono (Sym.loop (Q := RetR m (res m))
        (fun n st => ∃ j, n = cs.length - j ∧ Head k m q cs j st)
        (fun _ st ⟨j, hn, hH⟩ => Eventually.mono (hs.turn hp hc m hpre hself q cs j st hq hH) fun _ h => h.elim
          (fun hH' => .inr ⟨cs.length - (j + 1), by have := hH.lt; omega, j + 1, rfl, hH'⟩) .inl)
        ⟨0, rfl, hH⟩) fun _ h => post_of h

end

end

end X86.Pilot.FmAdd
