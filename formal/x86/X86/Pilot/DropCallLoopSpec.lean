module

public import X86.Pilot.DropCallLoop

/-!
# `DropCallLoop`'s contract

The blocks: element by element, each step's (its vector's block if the capacity is nonzero, or its callee's blocks at
the callee's machine). The precondition: the elements and the stack data memory, not wrapping, apart from each other
and the registry; every block owned, the blocks distinct, apart from each other and the elements; each callee's
precondition at its machine, its footprint apart from the registry, the stack and the blocks before it. `spec`: a code
whose walks pass `allOk` frees every block, the callees' and `free`'s contracts assumed.
-/

namespace X86.Pilot.DropCallLoop

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropFields (cs6 memR memR_iff allOf_of callRet)
open X86.Pilot.DropLoop (Aff Ph lenA cntA rd condK symOf vl)
open X86.Pilot.DropCallSeq (Step)

@[expose] public section

/-! ## Reading the check -/

section
variable {sh : Shape}

theorem mem_affs {rv : List (Reg64 × KV)} {p : Reg64 × Aff} (h : p ∈ affs rv) : (p.1, KV.aff p.2) ∈ rv := by
  unfold affs at h
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp h
  obtain ⟨r, k⟩ := q
  cases k with
  | aff a => simp only [Option.some.injEq] at he; subst he; exact hq
  | ew o => simp at he

theorem kvOk_aff {lp : Bool} {S : SState} {src : List (Reg64 × Aff)} {tr : Aff → Aff} {same : Bool} {r : Reg64}
    {a : Aff} (h : kvOk sh lp S src tr same (r, .aff a) = true) :
    r ≠ .rsp ∧ ∃ s a', S.reg r = some s ∧ rd (lsh sh) lp src 8 s = some a' ∧ a' = tr a := by
  simp only [kvOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  split at h
  · rename_i s hs
    split at h
    · rename_i a' ha'
      exact ⟨s, a', hs, ha', DropLoop.Aff.eqb_iff.mp h⟩
    · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem kvOk_ew {lp : Bool} {S : SState} {src : List (Reg64 × Aff)} {tr : Aff → Aff} {same : Bool} {r : Reg64}
    {o : Nat} (h : kvOk sh lp S src tr same (r, .ew o) = true) :
    r ≠ .rsp ∧ same = true ∧ o + 8 ≤ sh.esz ∧ S.reg r = some (.load 2 o 8) := by
  simp only [kvOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩

theorem regsOk_spec {S : SState} {B : Bnd} {tr : Aff → Aff} {same : Bool} {rv : List (Reg64 × KV)}
    (h : regsOk sh S B tr same rv = true) :
    (∀ p ∈ rv, kvOk sh (B.ph == .loop) S (affs B.rv) tr same p = true) ∧
    ∀ q, calleeSaved q = true → q ∉ rv.map Prod.fst → q ∉ sh.saves.map Prod.fst →
      S.reg q = some (.reg q) ∧ q ∉ B.rv.map Prod.fst := by
  simp only [regsOk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun q hq hn hs => ?_⟩
  have h3 := h.2 q (calleeSaved_mem hq)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
  rcases h3 with (h3 | h3) | ⟨h3, h4⟩
  · exact absurd (memR_iff.mp h3) hn
  · exact absurd (memR_iff.mp h3) hs
  · refine ⟨h3, fun hm => ?_⟩
    rw [memR_iff.mpr hm] at h4
    exact absurd h4 (by decide)

theorem tgtOk_spec {bs : List Bnd} {b j : Nat} {ph : Ph} {v : Nat} {fwd : Bool} {B : Bnd} {S : SState}
    {st call : Bool} (h : tgtOk sh bs b j ph v fwd B S st call = true) :
    ∃ i, (fwd = true → b < i) ∧ i < bs.length ∧ (bget bs i).j = j ∧ (bget bs i).ph = ph ∧ (bget bs i).v = v ∧
      regsOk sh S B (trOf B st) (B.ph == .loop && ph == .loop && !st) (bget bs i).rv = true ∧
      (call = true → ∀ p ∈ (bget bs i).rv, calleeSaved p.1 = true) := by
  unfold tgtOk at h
  split at h
  · rename_i i hi
    have hm := List.mem_of_find?_eq_some hi
    have hp := List.find?_some hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨hf, hj⟩, hph⟩, hv⟩ := hp
    refine ⟨i, fun hfw => ?_, List.mem_range.mp hm, hj, hph, hv, h.1, fun hc p hq => ?_⟩
    · rcases hf with hf | hf
      · rw [hfw] at hf; exact absurd hf (by decide)
      · exact hf
    · rcases h.2 with h5 | h5
      · rw [hc] at h5; exact absurd h5 (by decide)
      · exact h5 p hq
  · exact absurd h (by decide)

theorem exitOk_spec {S : SState} {B : Bnd} (h : exitOk sh S B = true) :
    popsOk S 1 sh.saves = true ∧ ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ B.rv.map Prod.fst := by
  simp only [exitOk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun q hq hn hm => ?_⟩
  have h3 := h.2 q (calleeSaved_mem hq)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
  rcases h3 with h3 | h3
  · exact hn (memR_iff.mp h3)
  · rw [memR_iff.mpr hm] at h3; exact absurd h3 (by decide)

variable {bs : List Bnd} {b jc : Nat} {lf : Leaf} {ph' : Ph} {v' : Nat} {st nz : Bool}

theorem stop_at {j : Nat} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .at j) :
    nz = false ∧ lf.S.reg .rsp = some (.ptr 1 8) ∧
    tgtOk sh bs b j ph' v' (decide (ph' = (bget bs b).ph) && v' == (bget bs b).v && !st) (bget bs b) lf.S st false =
      true := by
  simp only [stopOk, hs, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem stop_call {l : Label} {j : Nat} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .call l j) :
    j = jc ∧ (bget bs b).ph = .loop ∧ (bget bs b).v < sh.steps.length ∧ ph' = .loop ∧ v' = (bget bs b).v ∧
      st = false ∧ lf.S.reg .rsp = some (.ptr 1 0) ∧
      tgtOk sh bs b j .loop ((bget bs b).v + 1) false (bget bs b) lf.S false true = true ∧
      ((∃ c p, stepAt sh (bget bs b).v = .vec c p ∧ nz = true ∧ l = "free" ∧ lf.S.reg .rdi = some (.load 2 p 8)) ∨
       (∃ as, stepAt sh (bget bs b).v = .call l as ∧ nz = false ∧ ∀ a ∈ as, argOk sh lf.S a = true)) := by
  simp only [stopOk, hs, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  cases hst : stepAt sh (bget bs b).v with
  | vec c p =>
    simp only [hst, Bool.and_eq_true, beq_iff_eq] at h9
    exact .inl ⟨c, p, rfl, h9.1.1, h9.1.2, h9.2⟩
  | call l' as =>
    simp only [hst, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h9
    obtain ⟨⟨h10, h11⟩, h12⟩ := h9
    subst h11
    exact .inr ⟨as, rfl, h10, h12⟩

theorem stop_ret {a : Sym} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .ret a) :
    nz = false ∧ a = .load 1 (sh.P + 8) 8 ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧
      exitOk sh lf.S (bget bs b) = true ∧ ph' = .post := by
  simp only [stopOk, hs, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem stop_out {l : Label} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .out l) : False := by
  simp [stopOk, hs] at h

theorem stop_stuck {i : Nat} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .stuck i) : False := by
  simp [stopOk, hs] at h

theorem leafOk_spec (h : leafOk sh bs b jc lf = true) :
    lf.S.regions = DropLoop.regsOf (lsh sh) (bget bs b).ph ∧ writesWithin lf.S [(1, 0, 8)] = true ∧
      ∃ ph' v' st nz, adv sh (bget bs b) lf.conds = some (ph', v', st, nz) ∧
        stopOk sh bs b jc lf ph' v' st nz = true := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases ha : adv sh (bget bs b) lf.conds with
  | none => rw [ha] at h3; simp at h3
  | some r =>
    obtain ⟨ph', v', st, nz⟩ := r
    rw [ha] at h3
    exact ⟨ph', v', st, nz, rfl, h3⟩

theorem entryOk_spec (h : entryOk sh bs lf = true) :
    lf.S.regions = DropLoop.regsOf (lsh sh) .pre ∧ ∃ ph' v' st, adv sh B0 lf.conds = some (ph', v', st, false) ∧
      ((∃ j, lf.stop = .at j ∧ writesWithin lf.S [(1, 8, sh.P + 8)] = true ∧ lf.S.reg .rsp = some (.ptr 1 8) ∧
        (∀ p ∈ sh.saves, loadSym lf.S.mem 1 p.2 8 = .reg p.1) ∧ tgtOk sh bs 0 j ph' v' false B0 lf.S st false = true) ∨
       (∃ a, lf.stop = .ret a ∧ lf.S.mem = [] ∧ a = .load 1 (sh.P + 8) 8 ∧
        lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧ popsOk lf.S 1 [] = true ∧
        ph' = .post)) := by
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases ha : adv sh B0 lf.conds with
  | none => rw [ha] at h2; simp at h2
  | some r =>
    obtain ⟨ph', v', st, nz⟩ := r
    rw [ha] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨hnz, h3⟩ := h2
    subst hnz
    refine ⟨ph', v', st, rfl, ?_⟩
    cases hs : lf.stop with
    | «at» j =>
      rw [hs] at h3
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h3
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
      exact .inl ⟨j, rfl, h4, h5, h6, h7⟩
    | ret a =>
      rw [hs] at h3
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
      obtain ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩ := h3
      exact .inr ⟨a, rfl, h4, h5, h6, h7, h8⟩
    | call l j => rw [hs] at h3; simp at h3
    | out l => rw [hs] at h3; simp at h3
    | stuck i => rw [hs] at h3; simp at h3

theorem offOk_spec (h : offOk sh = true) :
    (∀ v < sh.steps.length, ∀ c p, stepAt sh v = .vec c p → c + 8 ≤ sh.esz ∧ p + 8 ≤ sh.esz) ∧
    (∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) := by
  simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun v hv c p hs => ?_, h.2⟩
  have hm := DropCall.getD_mem (a := Step.vec 0 0) hv
  have h1 := h.1 _ hm
  unfold stepAt at hs
  rw [hs] at h1
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h1

theorem bndOk_spec {B : Bnd} (h : bndOk sh B = true) :
    (B.ph = .pre → B.v = 0) ∧ (B.ph = .loop → B.v ≤ sh.steps.length) ∧ (B.ph = .post → B.v = 0) ∧
      ∀ r o, (r, KV.ew o) ∈ B.rv → B.ph = .loop ∧ o + 8 ≤ sh.esz := by
  simp only [bndOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun r o hm => ?_⟩
  · rw [hp] at h1; simpa using h1
  · rw [hp] at h1; simpa using h1
  · rw [hp] at h1; simpa using h1
  · have := h2 _ hm
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

theorem allOk_spec {c : List Directive} {jt : List (Nat × Nat)} (h : allOk sh c jt bs = true) :
    offOk sh = true ∧ (∀ B ∈ bs, bndOk sh B = true) ∧
    (∃ lv, run c jt (bs.map (·.j)) 0 (eS sh) = some lv ∧ ∀ lf ∈ lv, entryOk sh bs lf = true) ∧
    ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.j)) (bget bs b).j (bS sh (bget bs b)) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, fun b hb => ?_⟩
  · split at h3
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h3 lf hl⟩
    · exact absurd h3 (by decide)
  · have h5 := h4 b (List.mem_range.mpr hb)
    split at h5
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h5 lf hl⟩
    · exact absurd h5 (by decide)

theorem bget_mem {b : Nat} (h : b < bs.length) : bget bs b ∈ bs := by
  unfold bget
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem callRet_of {lv : List Leaf} (h : ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true) :
    ∀ lf ∈ lv, ∀ l i, lf.stop = .call l i → i = callRet lv := by
  intro lf hl l i hs
  obtain ⟨-, -, ph', v', st, nz, -, hst⟩ := leafOk_spec (h lf hl)
  exact (stop_call hst hs).1

end

/-! ## The contract -/

section
variable [AllocModel] (sh : Shape) (C : Nat → Callee)

def ptrOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
def elemOf (m : MachineData) (i : Nat) : BitVec 64 := ptrOf m + BitVec.ofNat 64 (sh.esz * i)
def ewOf (m : MachineData) (i o : Nat) : BitVec 64 := word m.dmem (elemOf sh m i + BitVec.ofNat 64 o)
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (sh.P + 8)
def W (m : MachineData) : BitVec 64 := F sh m - BitVec.ofNat 64 (stack + sh.D)
def sz (m : MachineData) (p : BitVec 64) : Nat := (live m.dmem p).getD 0

def kvVal (m : MachineData) (i : Nat) : KV → BitVec 64
  | .aff a => vl (lsh sh) m i a
  | .ew o => ewOf sh m i o

def argVal (m : MachineData) (i : Nat) : Sym → BitVec 64
  | .load _ o _ => ewOf sh m i o
  | .ptr _ o => elemOf sh m i + BitVec.ofInt 64 o
  | _ => 0

/-- The callee's machine at element `i`. -/
def callIn (m : MachineData) (i : Nat) (as : List (Reg64 × Sym)) : MachineData :=
  setRegs m ((.rsp, F sh m) :: as.map fun a => (a.1, argVal sh m i a.2))

def vblk (m : MachineData) (i c p : Nat) : List (BitVec 64 × Nat) :=
  if ewOf sh m i c = 0 then [] else [(ewOf sh m i p, sz m (ewOf sh m i p))]

/-- Step `v` of element `i`: its vector's block, or its callee's. -/
def sblk (m : MachineData) (i v : Nat) : List (BitVec 64 × Nat) :=
  match stepAt sh v with
  | .vec c p => vblk sh m i c p
  | .call _ as => (C v).blk (callIn sh m i as)

def slot (m : MachineData) (j : Nat) : List (BitVec 64 × Nat) :=
  sblk sh C m (j / sh.steps.length) (j % sh.steps.length)
def upto (m : MachineData) (n : Nat) : List (BitVec 64 × Nat) := ((List.range n).map (slot sh C m)).flatten
def blocks (m : MachineData) : List (BitVec 64 × Nat) := upto sh C m (nOf m * sh.steps.length)

/-- A position's steps done. -/
def lin (m : MachineData) : Ph → Nat → Nat → Nat
  | .pre, _, _ => 0
  | .loop, v, i => i * sh.steps.length + v
  | .post, _, _ => nOf m * sh.steps.length

/-- The measure's position. -/
def lin2 (m : MachineData) : Ph → Nat → Nat → Nat
  | .pre, _, _ => 0
  | .loop, v, i => 1 + i * (sh.steps.length + 1) + v
  | .post, _, _ => 2 + nOf m * (sh.steps.length + 1)

def ValidP (m : MachineData) : Ph → Nat → Nat → Prop
  | .pre, v, i => v = 0 ∧ i = 0
  | .loop, v, i => v ≤ sh.steps.length ∧ i < nOf m
  | .post, v, _ => v = 0

def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W sh m) (stack + sh.D + sh.P + 16) ∧ Apart b.1 b.2 (ptrOf m) (sh.esz * nOf m)

/-- The precondition. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + sh.D + sh.P + 8 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W sh m) (stack + sh.D + sh.P + 16)
  wNw : NoWrap (W sh m) (stack + sh.D + sh.P + 16)
  wG : Apart (W sh m) (stack + sh.D + sh.P + 16) base size
  df : m.df = false
  sW : Apart (ptrOf m) 0 (W sh m) (stack + sh.D + sh.P + 16)
  tMap : Mapped m.dmem (ptrOf m) (sh.esz * nOf m)
  tNw : NoWrap (ptrOf m) (sh.esz * nOf m)
  tW : Apart (ptrOf m) (sh.esz * nOf m) (W sh m) (stack + sh.D + sh.P + 16)
  tG : Apart (ptrOf m) (sh.esz * nOf m) base size
  own : ∀ b ∈ blocks sh C m, OwnB sh m b
  dist : (blocks sh C m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2
  cq : ∀ i < nOf m, ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as → (C v).Q (callIn sh m i as)
  cfoot : ∀ i < nOf m, ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
    ∀ x ∈ (C v).foot (callIn sh m i as), NoWrap x.1 x.2 ∧ Apart x.1 x.2 base size ∧
      Apart x.1 x.2 (W sh m) (stack + sh.D + sh.P + 16) ∧
      ∀ b ∈ upto sh C m (i * sh.steps.length + v), Apart b.1 b.2 x.1 x.2

/-- The postcondition: every block freed, the stack below RSP the only other change; the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  Eff m m' (blocks sh C m) (W sh m) (stack + sh.D + sh.P + 8) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r

def R (m : MachineData) (ph : Ph) (i : Nat) : List (BitVec 64 × Nat) := DropLoop.R (lsh sh) m ph i

/-- **At a boundary** `B`, index `i`. -/
structure At (m : MachineData) (B : Bnd) (i : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = F sh m + BitVec.ofNat 64 8
  regs : ∀ p ∈ B.rv, reg d p.1 = kvVal sh m i p.2
  keep : ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ B.rv.map Prod.fst → reg d q = reg m q
  saves : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : ∀ j < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)
  store : ∀ j < sh.esz * nOf m,
    d.dmem.get? (ptrOf m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 j)
  eff : Eff m d (upto sh C m (lin sh m B.ph B.v i)) (W sh m) (stack + sh.D + sh.P + 8)

def nxI (i : Nat) : Bool → Nat
  | false => i
  | true => i + 1

variable {sh C}

/-! ## The blocks -/

theorem upto_succ (m : MachineData) (n : Nat) : upto sh C m (n + 1) = upto sh C m n ++ slot sh C m n := by
  simp only [upto, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem upto_le (m : MachineData) {n n' : Nat} (h : n ≤ n') : ∃ r, upto sh C m n' = upto sh C m n ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.append_nil]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨r ++ slot sh C m (n + k), by rw [← Nat.add_assoc, upto_succ, hr, List.append_assoc]⟩

omit [AllocModel] in
theorem divmod {L i v : Nat} (hv : v < L) : (i * L + v) / L = i ∧ (i * L + v) % L = v := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < L), Nat.div_eq_of_lt hv, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem upto_step (m : MachineData) {i v : Nat} (hv : v < sh.steps.length) :
    upto sh C m (i * sh.steps.length + v + 1) = upto sh C m (i * sh.steps.length + v) ++ sblk sh C m i v := by
  rw [upto_succ]
  unfold slot
  rw [(divmod hv).1, (divmod hv).2]

omit [AllocModel] in
theorem slot_le {L i v n : Nat} (hi : i < n) (hv : v < L) : i * L + v + 1 ≤ n * L := by
  have := Nat.mul_le_mul_right L (show i + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  omega

theorem own_upto {m : MachineData} (hpre : Pre sh C m) {n : Nat} (hn : n ≤ nOf m * sh.steps.length)
    {b : BitVec 64 × Nat} (hb : b ∈ upto sh C m n) : OwnB sh m b := by
  obtain ⟨r, hr⟩ := upto_le (sh := sh) (C := C) m hn
  exact hpre.own b (by unfold blocks; rw [hr]; exact List.mem_append_left _ hb)

theorem own_step {m : MachineData} (hpre : Pre sh C m) {i v : Nat} (hi : i < nOf m) (hv : v < sh.steps.length)
    {b : BitVec 64 × Nat} (hb : b ∈ sblk sh C m i v) : OwnB sh m b :=
  own_upto hpre (slot_le hi hv) (by rw [upto_step m hv]; exact List.mem_append_right _ hb)

theorem dist_step {m : MachineData} (hpre : Pre sh C m) {i v : Nat} (hi : i < nOf m) (hv : v < sh.steps.length)
    {b b' : BitVec 64 × Nat} (hb : b ∈ upto sh C m (i * sh.steps.length + v)) (hb' : b' ∈ sblk sh C m i v) :
    b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨r, hr⟩ := upto_le (sh := sh) (C := C) m (slot_le hi hv)
  have h := hpre.dist
  unfold blocks at h
  rw [hr, upto_step m hv, List.pairwise_append, List.pairwise_append] at h
  exact h.1.2.2 b hb b' hb'

omit [AllocModel] in
theorem lin_le {m : MachineData} {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i) :
    lin sh m ph v i ≤ nOf m * sh.steps.length := by
  cases ph with
  | pre => exact Nat.zero_le _
  | loop =>
    obtain ⟨h1, h2⟩ := hv
    have := Nat.mul_le_mul_right sh.steps.length (show i + 1 ≤ nOf m by omega)
    rw [Nat.succ_mul] at this
    show i * sh.steps.length + v ≤ _
    omega
  | post => exact Nat.le_refl _

omit [AllocModel] in
theorem lin2_le {m : MachineData} {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i) :
    lin2 sh m ph v i ≤ 2 + nOf m * (sh.steps.length + 1) := by
  cases ph with
  | pre => exact Nat.zero_le _
  | loop =>
    obtain ⟨h1, h2⟩ := hv
    have := Nat.mul_le_mul_right (sh.steps.length + 1) (show i + 1 ≤ nOf m by omega)
    rw [Nat.succ_mul] at this
    show 1 + i * (sh.steps.length + 1) + v ≤ _
    omega
  | post => exact Nat.le_refl _

theorem clear_of {m : MachineData} {b : BitVec 64 × Nat} (h : OwnB sh m b) :
    Clear b (W sh m) (stack + sh.D + sh.P + 8) :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.mono (Nat.le_refl _) (by omega)⟩

/-! ## The stack -/

theorem nat_of {m : MachineData} (hpre : Pre sh C m) :
    (F sh m).toNat = (rspOf m).toNat - (sh.P + 8) ∧
      (W sh m).toNat = (rspOf m).toNat - (sh.P + 8) - (stack + sh.D) := by
  have h := hpre.sp
  have hl := (rspOf m).isLt
  constructor
  · unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold W F; rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

omit [AllocModel] in
theorem rsp_eq (m : MachineData) : F sh m + BitVec.ofNat 64 (sh.P + 8) = rspOf m := BitVec.sub_add_cancel _ _
theorem wF (m : MachineData) : W sh m + BitVec.ofNat 64 (stack + sh.D) = F sh m := BitVec.sub_add_cancel _ _

theorem w_off {m : MachineData} (hpre : Pre sh C m) {a : BitVec 64} {o : Nat}
    (ha : a.toNat = (W sh m).toNat + o) (ho : o ≤ stack + sh.D + sh.P + 8) : a = W sh m + BitVec.ofNat 64 o := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have := ho
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), ha]

theorem sub_off {m : MachineData} (hpre : Pre sh C m) {K : Nat} (hK : K ≤ stack + sh.D) :
    F sh m - BitVec.ofNat 64 K = W sh m + BitVec.ofNat 64 (stack + sh.D - K) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have hsp := hpre.sp
  refine w_off hpre ?_ (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hF, hW]
  have hl := (rspOf m).isLt
  rw [Nat.mod_eq_of_lt (by omega : K < 2 ^ 64)]
  omega

theorem win_in {m : MachineData} (hpre : Pre sh C m) {K : Nat} (hK : K ≤ stack + sh.D) :
    ∀ q, InRange (F sh m - BitVec.ofNat 64 K) K q → InRange (W sh m) (stack + sh.D + sh.P + 8) q := by
  intro q hq
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [sub_off hpre hK] at hq
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0; unfold InRange at hq; omega
  · exact hq.widen (by omega) (hpre.wNw.mono (by omega)) hpos

theorem in_win {m : MachineData} (hpre : Pre sh C m) {q : BitVec 64} (h : InRange (F sh m) 8 q) :
    InRange (W sh m) (stack + sh.D + sh.P + 8) q := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF] at h
  exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)

theorem win_mapped {m d : MachineData} (hpre : Pre sh C m) {n : Nat} (hn : n ≤ nOf m * sh.steps.length)
    (he : Eff m d (upto sh C m n) (W sh m) (stack + sh.D + sh.P + 8)) :
    Mapped d.dmem (W sh m) (stack + sh.D + sh.P + 16) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn', -, hw, -⟩ := own_upto hpre hn hb
    exact ⟨hn', hw.symm⟩

theorem frame_ok {m d : MachineData} (hpre : Pre sh C m) {n : Nat} (hn : n ≤ nOf m * sh.steps.length)
    (he : Eff m d (upto sh C m n) (W sh m) (stack + sh.D + sh.P + 8)) :
    Mapped d.dmem (F sh m) (sh.P + 16) ∧ NoWrap (F sh m) (sh.P + 16) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF]
  exact ⟨(win_mapped hpre hn he).shift (by omega), hpre.wNw.shift (by omega) (by omega)⟩

/-! ## The elements -/

theorem elem_nat {m : MachineData} (hpre : Pre sh C m) {i : Nat} (hi : i < nOf m) :
    (elemOf sh m i).toNat = (ptrOf m).toNat + sh.esz * i ∧ sh.esz * i + sh.esz ≤ sh.esz * nOf m := by
  have h1 := Nat.mul_le_mul_left sh.esz (show i + 1 ≤ nOf m by omega)
  rw [Nat.mul_succ] at h1
  have t0 := hpre.tNw
  unfold NoWrap at t0
  refine ⟨?_, h1⟩
  unfold elemOf
  rcases Nat.eq_zero_or_pos sh.esz with h0 | h0
  · rw [h0, Nat.zero_mul, BitVec.add_zero, Nat.add_zero]
  · rw [toNat_add_ofNat _ _ (by omega)]

theorem store_mapped {m d : MachineData} (hpre : Pre sh C m)
    (hst : ∀ j < sh.esz * nOf m, d.dmem.get? (ptrOf m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 j))
    {i : Nat} (hi : i < nOf m) : Mapped d.dmem (elemOf sh m i) sh.esz ∧ NoWrap (elemOf sh m i) sh.esz := by
  obtain ⟨-, h1⟩ := elem_nat hpre hi
  have t0 := hpre.tNw
  unfold NoWrap at t0
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold elemOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hst _ (by omega)]
    exact hpre.tMap _ (by omega)
  · unfold NoWrap; rw [(elem_nat hpre hi).1]; omega

theorem ew_eq {m d : MachineData} (hpre : Pre sh C m)
    (hst : ∀ j < sh.esz * nOf m, d.dmem.get? (ptrOf m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 j))
    {i o : Nat} (hi : i < nOf m) (ho : o + 8 ≤ sh.esz) :
    word d.dmem (elemOf sh m i + BitVec.ofNat 64 o) = ewOf sh m i o := by
  obtain ⟨-, h1⟩ := elem_nat hpre hi
  unfold ewOf
  refine word_congr fun j hj => ?_
  unfold elemOf
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hst _ (by omega)]

end

section
variable [AllocModel] {sh : Shape} {C : Nat → Callee}

/-! ## The walks' environments -/

theorem env_ok [Labels] {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hew : ∀ r o, (r, KV.ew o) ∈ B.rv → B.ph = .loop ∧ o + 8 ≤ sh.esz) (hat : At sh C m B i d) (ret : BitVec 64) :
    (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) (bS sh B) d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have sW := hpre.sW; have tW := hpre.tW; have t0 := hpre.tNw; have w0 := hpre.wNw
  unfold Apart at sW tW; unfold NoWrap at t0 w0
  obtain ⟨hFm, hFn⟩ := frame_ok hpre (lin_le hv) hat.eff
  have hp0 : NoWrap (ptrOf m) 0 := by unfold NoWrap; have := (ptrOf m).isLt; omega
  have hab : Apart (ptrOf m) 0 (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have hcur : Mapped d.dmem (DropLoop.cB (lsh sh) m B.ph i) (DropLoop.cN (lsh sh) B.ph) ∧
      NoWrap (DropLoop.cB (lsh sh) m B.ph i) (DropLoop.cN (lsh sh) B.ph) ∧
      Apart (ptrOf m) 0 (DropLoop.cB (lsh sh) m B.ph i) (DropLoop.cN (lsh sh) B.ph) ∧
      Apart (F sh m) (sh.P + 16) (DropLoop.cB (lsh sh) m B.ph i) (DropLoop.cN (lsh sh) B.ph) := by
    by_cases hl : B.ph = .loop
    · have hi : i < nOf m := by rw [hl] at hv; exact hv.2
      obtain ⟨he1, he2⟩ := elem_nat hpre hi
      obtain ⟨hm1, hm2⟩ := store_mapped hpre hat.store hi
      simp only [DropLoop.cB, DropLoop.cN, hl, ↓reduceIte]
      refine ⟨hm1, hm2, ?_, ?_⟩
      · show Apart (ptrOf m) 0 (elemOf sh m i) sh.esz
        unfold Apart; rw [he1]; omega
      · show Apart (F sh m) (sh.P + 16) (elemOf sh m i) sh.esz
        unfold Apart; rw [he1, hF]; rw [hW] at tW; omega
    · simp only [DropLoop.cB, DropLoop.cN, hl, ↓reduceIte]
      refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), hp0, ?_, hab.symm⟩
      show Apart (ptrOf m) 0 (ptrOf m) 0
      unfold Apart; omega
  obtain ⟨hcm, hcn, hac, hbc⟩ := hcur
  refine ⟨Env.wf_of ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), hp0⟩, ⟨hFm, hFn⟩, ⟨hcm, hcn⟩, trivial⟩ ?_,
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_⟩ trivial trivial trivial⟩
  · refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun e he => absurd he List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · exact hab
      · rw [List.mem_singleton] at he; subst he; exact hac
    · rw [List.mem_singleton] at he; subst he; exact hbc
  · exact hat.rsp.trans (eval_ptr rfl 8).symm
  · refine allOf_of fun p hp => ?_
    obtain ⟨⟨r, k⟩, hq, rfl⟩ := List.mem_map.mp hp
    cases k with
    | aff a => exact (DropLoop.symOf_eval (sh := lsh sh) (ph := B.ph) (hat.regs _ hq)).symm
    | ew o =>
      obtain ⟨hl, ho⟩ := hew r o hq
      have hi : i < nOf m := by rw [hl] at hv; exact hv.2
      have hR : (R sh m B.ph i)[2]? = some (elemOf sh m i, sh.esz) := by
        rw [hl]; rfl
      show reg d r = (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).load 2 o 8
      rw [hat.regs _ hq, load_eq hR (store_mapped hpre hat.store hi).1 ho, ew_eq hpre hat.store hi ho]
      rfl

theorem rd_at [Labels] {m d : MachineData} {B : Bnd} {i : Nat} (hat : At sh C m B i d) {ret : BitVec 64} :
    ∀ s a, rd (lsh sh) (B.ph == .loop) (affs B.rv) 8 s = some a →
      s.eval (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) = vl (lsh sh) m i a :=
  DropLoop.rd_eval (Env.base_eq rfl)
    (fun hl => by have : B.ph = .loop := beq_iff_eq.mp hl; simp [R, DropLoop.R, DropLoop.cB, this])
    (fun p hp => hat.regs _ (mem_affs hp)) (fun o ho => absurd ho (by show ¬(o + 8 ≤ 0); omega))
    (fun c p l ho => by simp [lsh] at ho) 8

theorem ew_at [Labels] {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hat : At sh C m B i d) {ret : BitVec 64} :
    B.ph = .loop → ∀ o, o + 8 ≤ sh.esz →
      (Sym.load 2 o 8).eval (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) = ewOf sh m i o := by
  intro hl o ho
  have hi : i < nOf m := by rw [hl] at hv; exact hv.2
  have hR : (R sh m B.ph i)[2]? = some (elemOf sh m i, sh.esz) := by rw [hl]; rfl
  show (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).load 2 o 8 = _
  rw [load_eq hR (store_mapped hpre hat.store hi).1 ho, ew_eq hpre hat.store hi ho]

omit [AllocModel] in
theorem tr_val {m : MachineData} {B : Bnd} {i : Nat} {st : Bool} (h0 : B.ph = .pre → i = 0 ∧ st = false) (a : Aff) :
    vl (lsh sh) m i (trOf B st a) = vl (lsh sh) m (nxI i st) a := by
  unfold trOf
  by_cases hp : B.ph = .pre
  · simp only [hp, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := h0 hp
    exact DropLoop.Aff.val_at0 a 0
  · simp only [hp, ↓reduceIte]
    cases st
    · rfl
    · exact DropLoop.Aff.val_nx a

omit [AllocModel] in
/-- A target's registers at a leaf, read. -/
theorem regs_read [Labels] {E : Env} {m d1 : MachineData} {S : SState} (hm : Match E S d1) {B : Bnd} {i : Nat}
    (hrd : ∀ s a, rd (lsh sh) (B.ph == .loop) (affs B.rv) 8 s = some a → s.eval E = vl (lsh sh) m i a)
    (hew : B.ph = .loop → ∀ o, o + 8 ≤ sh.esz → (Sym.load 2 o 8).eval E = ewOf sh m i o)
    (hkB : ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ B.rv.map Prod.fst → E.regs q = reg m q)
    {st : Bool} (h0 : B.ph = .pre → i = 0 ∧ st = false) {ph' : Ph} {rv : List (Reg64 × KV)}
    (hr : regsOk sh S B (trOf B st) (B.ph == .loop && ph' == .loop && !st) rv = true) :
    (∀ p ∈ rv, reg d1 p.1 = kvVal sh m (nxI i st) p.2) ∧
      ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ rv.map Prod.fst → reg d1 q = reg m q := by
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  refine ⟨fun p hp => ?_, fun q hq hs hn => ?_⟩
  · obtain ⟨r, k⟩ := p
    have hk := r1 _ hp
    cases k with
    | aff a =>
      obtain ⟨-, s, a', hs, hrd', ha'⟩ := kvOk_aff hk
      rw [ha'] at hrd'
      exact (hm.regs r _ hs).trans ((hrd s _ hrd').trans (tr_val h0 a))
    | ew o =>
      obtain ⟨-, hsame, ho, hs⟩ := kvOk_ew hk
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsame
      obtain ⟨⟨hl, -⟩, hst⟩ := hsame
      subst hst
      exact (hm.regs r _ hs).trans (hew hl o ho)
  · obtain ⟨h1, h2⟩ := r2 q hq hn hs
    exact (hm.regs q _ h1).trans (hkB q hq hs h2)

/-! ## Where a leaf's conditions lead -/

omit [AllocModel] in
theorem cap_eval [Labels] {E : Env} {m : MachineData} {i c : Nat}
    (hew : ∀ o, o + 8 ≤ sh.esz → (Sym.load 2 o 8).eval E = ewOf sh m i o) (hc : c + 8 ≤ sh.esz) :
    (zeroE c).eval E = (ewOf sh m i c == 0) := by
  simp only [zeroE, SBool.eval, CmpOp.apply, low_W64]
  rw [hew c hc]
  rfl

omit [AllocModel] in
theorem flip_eq {x b f : Bool} (h : b = (x != f)) : x = (b != f) := by
  subst h; cases x <;> cases f <;> rfl

omit [AllocModel] in
theorem advK_spec [Labels] {E : Env} {m : MachineData} {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hrd : ∀ s a, rd (lsh sh) (B.ph == .loop) (affs B.rv) 8 s = some a → s.eval E = vl (lsh sh) m i a)
    {c : SBool} {b : Bool} (hc : c.eval E = b) {r : Ph × Nat × Bool × Bool} (ha : advK sh B c b = some r) :
    (B.ph = .pre ∧ r = (if nOf m = 0 then .post else .loop, 0, false, false)) ∨
    (B.ph = .loop ∧ B.v = sh.steps.length ∧ r = (if i + 1 = nOf m then .post else .loop, 0, true, false)) := by
  unfold advK at ha
  split at ha
  · rename_i d f hk
    have hce := DropLoop.condK_eval hrd hk
    rw [hc] at hce
    have hflip := flip_eq hce
    split at ha
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, DropLoop.Aff.eqb_iff] at hcond
      obtain ⟨hp, hd⟩ := hcond
      have hz : (vl (lsh sh) m i d == 0) = (nOf m == 0) := DropLoop.len_zero hd
      have hb : (b != f) = (nOf m == 0) := hflip.symm.trans hz
      rw [hb] at ha
      simp only [beq_iff_eq, Option.some.injEq] at ha
      exact .inl ⟨hp, ha.symm⟩
    · split at ha
      · rename_i _ hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, DropLoop.Aff.eqb_iff] at hcond
        obtain ⟨⟨hp, hvl⟩, hd⟩ := hcond
        have hi : i < nOf m := by rw [hp] at hv; exact hv.2
        have hz : (vl (lsh sh) m i d == 0) = (i + 1 == nOf m) := DropLoop.cnt_zero (sh := lsh sh) hi hd
        have hb : (b != f) = (i + 1 == nOf m) := hflip.symm.trans hz
        rw [hb] at ha
        simp only [beq_iff_eq, Option.some.injEq] at ha
        exact .inr ⟨hp, hvl, ha.symm⟩
      · cases ha
  · cases ha

/-- **Where a leaf's conditions lead**: a valid position; nothing freed by the way, or the current capacity found
nonzero; the measure not down, and up unless nothing moved. -/
theorem adv_spec [Labels] {E : Env} {m : MachineData} (hoff : offOk sh = true) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i)
    (hrd : ∀ s a, rd (lsh sh) (B.ph == .loop) (affs B.rv) 8 s = some a → s.eval E = vl (lsh sh) m i a)
    (hew : B.ph = .loop → ∀ o, o + 8 ≤ sh.esz → (Sym.load 2 o 8).eval E = ewOf sh m i o)
    {cs : List (SBool × Bool)} (hcd : CondsOk E cs) {ph' : Ph} {v' : Nat} {st nz : Bool}
    (ha : adv sh B cs = some (ph', v', st, nz)) :
    ValidP sh m ph' v' (nxI i st) ∧ (B.ph = .pre → i = 0 ∧ st = false) ∧
    (nz = false → upto sh C m (lin sh m ph' v' (nxI i st)) = upto sh C m (lin sh m B.ph B.v i)) ∧
    (nz = true → ph' = .loop ∧ v' = B.v ∧ st = false ∧ B.ph = .loop ∧
      ∃ c p, stepAt sh B.v = .vec c p ∧ B.v < sh.steps.length ∧ ewOf sh m i c ≠ 0) ∧
    lin2 sh m B.ph B.v i ≤ lin2 sh m ph' v' (nxI i st) ∧
    ((ph' = B.ph ∧ v' = B.v ∧ st = false) ∨ lin2 sh m B.ph B.v i < lin2 sh m ph' v' (nxI i st)) := by
  obtain ⟨hvo, -⟩ := offOk_spec hoff
  have hpre0 : B.ph = .pre → i = 0 := fun hp => by rw [hp] at hv; exact hv.2
  have hK : ∀ c b, c.eval E = b → advK sh B c b = some (ph', v', st, nz) →
      ValidP sh m ph' v' (nxI i st) ∧ (B.ph = .pre → i = 0 ∧ st = false) ∧
      (nz = false → upto sh C m (lin sh m ph' v' (nxI i st)) = upto sh C m (lin sh m B.ph B.v i)) ∧
      (nz = true → ph' = .loop ∧ v' = B.v ∧ st = false ∧ B.ph = .loop ∧
        ∃ c p, stepAt sh B.v = .vec c p ∧ B.v < sh.steps.length ∧ ewOf sh m i c ≠ 0) ∧
      lin2 sh m B.ph B.v i ≤ lin2 sh m ph' v' (nxI i st) ∧
      ((ph' = B.ph ∧ v' = B.v ∧ st = false) ∨ lin2 sh m B.ph B.v i < lin2 sh m ph' v' (nxI i st)) := by
    intro c b hc ha
    rcases advK_spec hv hrd hc ha with ⟨hp, he⟩ | ⟨hp, hvL, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      have hi := hpre0 hp
      subst hi
      rw [hp]
      by_cases hn : nOf m = 0
      · have hif : (if nOf m = 0 then Ph.post else Ph.loop) = .post := by simp [hn]
        rw [hif]
        refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ?_, fun h => absurd h (by decide), ?_, .inr ?_⟩
        · show upto sh C m (nOf m * sh.steps.length) = upto sh C m 0
          rw [hn, Nat.zero_mul]
        · show 0 ≤ 2 + nOf m * (sh.steps.length + 1); omega
        · show 0 < 2 + nOf m * (sh.steps.length + 1); omega
      · have hif : (if nOf m = 0 then Ph.post else Ph.loop) = .loop := by simp [hn]
        rw [hif]
        refine ⟨?_, fun _ => ⟨rfl, rfl⟩, fun _ => ?_, fun h => absurd h (by decide), ?_, .inr ?_⟩
        · show 0 ≤ sh.steps.length ∧ 0 < nOf m; omega
        · show upto sh C m (0 * sh.steps.length + 0) = upto sh C m 0
          rw [Nat.zero_mul]
        · show 0 ≤ 1 + 0 * (sh.steps.length + 1) + 0; omega
        · show 0 < 1 + 0 * (sh.steps.length + 1) + 0; omega
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      have hi : i < nOf m := by rw [hp] at hv; exact hv.2
      rw [hp, hvL]
      by_cases hn : i + 1 = nOf m
      · have hif : (if i + 1 = nOf m then Ph.post else Ph.loop) = .post := by simp [hn]
        rw [hif]
        refine ⟨rfl, fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), ?_, .inr ?_⟩
        · show upto sh C m (nOf m * sh.steps.length) = upto sh C m (i * sh.steps.length + sh.steps.length)
          rw [← hn, Nat.succ_mul]
        · show 1 + i * (sh.steps.length + 1) + sh.steps.length ≤ 2 + nOf m * (sh.steps.length + 1)
          rw [← hn, Nat.succ_mul]; omega
        · show 1 + i * (sh.steps.length + 1) + sh.steps.length < 2 + nOf m * (sh.steps.length + 1)
          rw [← hn, Nat.succ_mul]; omega
      · have hif : (if i + 1 = nOf m then Ph.post else Ph.loop) = .loop := by simp [hn]
        rw [hif]
        refine ⟨?_, fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), ?_, .inr ?_⟩
        · show 0 ≤ sh.steps.length ∧ i + 1 < nOf m; omega
        · show upto sh C m ((i + 1) * sh.steps.length + 0) = upto sh C m (i * sh.steps.length + sh.steps.length)
          rw [Nat.succ_mul, Nat.add_zero]
        · show 1 + i * (sh.steps.length + 1) + sh.steps.length ≤ 1 + (i + 1) * (sh.steps.length + 1) + 0
          rw [Nat.succ_mul]; omega
        · show 1 + i * (sh.steps.length + 1) + sh.steps.length < 1 + (i + 1) * (sh.steps.length + 1) + 0
          rw [Nat.succ_mul]; omega
  unfold adv at ha
  match cs, hcd, ha with
  | [], _, ha =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    exact ⟨hv, fun hp => ⟨hpre0 hp, rfl⟩, fun _ => rfl, fun h => absurd h (by decide), Nat.le_refl _,
      .inl ⟨rfl, rfl, rfl⟩⟩
  | [(c, b)], hcd, ha =>
    have hc : c.eval E = b := hcd.1
    by_cases hph : B.ph = .loop
    · obtain ⟨c0, p0, hst⟩ | ⟨l0, as0, hst⟩ :
          (∃ c p, stepAt sh B.v = .vec c p) ∨ (∃ l as, stepAt sh B.v = .call l as) := by
        cases stepAt sh B.v <;> simp
      · simp only [hph, hst] at ha
        split at ha
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨hvl, rfl⟩ := hcond
          have hc0 := hvo _ hvl c0 p0 hst
          rw [cap_eval (hew hph) hc0.1] at hc
          have hiv : B.v ≤ sh.steps.length ∧ i < nOf m := by rw [hph] at hv; exact hv
          rw [hph]
          cases b with
          | false =>
            simp only [Bool.not_false, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at ha
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
            refine ⟨hiv, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl, rfl,
              c0, p0, hst, hvl, fun h => ?_⟩, Nat.le_refl _, .inl ⟨rfl, rfl, rfl⟩⟩
            rw [h] at hc; exact absurd hc (by decide)
          | true =>
            simp only [Bool.not_true, Option.some.injEq, Prod.mk.injEq, ↓reduceIte] at ha
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
            have hz : ewOf sh m i c0 = 0 := beq_iff_eq.mp hc
            refine ⟨⟨hvl, hiv.2⟩, fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), ?_,
              .inr ?_⟩
            · show upto sh C m (i * sh.steps.length + (B.v + 1)) = upto sh C m (i * sh.steps.length + B.v)
              rw [← Nat.add_assoc, upto_step m hvl]
              simp only [sblk, hst, vblk, hz, ↓reduceIte, List.append_nil]
            · show 1 + i * (sh.steps.length + 1) + B.v ≤ 1 + i * (sh.steps.length + 1) + (B.v + 1); omega
            · show 1 + i * (sh.steps.length + 1) + B.v < 1 + i * (sh.steps.length + 1) + (B.v + 1); omega
        · exact hK c b hc ha
      · simp only [hph, hst] at ha
        exact hK c b hc ha
    · have ha' : advK sh B c b = some (ph', v', st, nz) := by
        cases hp : B.ph with
        | loop => exact absurd hp hph
        | pre => simp only [hp] at ha; exact ha
        | post => simp only [hp] at ha; exact ha
      exact hK c b hc ha'
  | _ :: _ :: _, _, ha => cases ha

end

section
variable [AllocModel] {sh : Shape} {C : Nat → Callee}

/-! ## The steps -/

theorem walk_same [Labels] {m d d' : MachineData} (hpre : Pre sh C m) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh C m B i d) {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true) :
    SameOutside d.dmem d'.dmem (InRange (F sh m) 8) := by
  have h := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 0) (hi := 8) rfl
    ((frame_ok hpre (lin_le hv) hat.eff).2.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

omit [AllocModel] in
theorem keep3 {m d d' : MachineData} {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (e1 : ∀ p ∈ sh.saves, ∀ j < 8, ¬X (F sh m + BitVec.ofNat 64 p.2 + BitVec.ofNat 64 j))
    (e2 : ∀ j < 8, ¬X (rspOf m + BitVec.ofNat 64 j)) (e3 : ∀ j < sh.esz * nOf m, ¬X (ptrOf m + BitVec.ofNat 64 j))
    (h1 : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1)
    (h2 : ∀ j < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j))
    (h3 : ∀ j < sh.esz * nOf m,
      d.dmem.get? (ptrOf m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 j)) :
    (∀ p ∈ sh.saves, word d'.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1) ∧
    (∀ j < 8, d'.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)) ∧
    (∀ j < sh.esz * nOf m,
      d'.dmem.get? (ptrOf m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 j)) :=
  ⟨fun p hp => (hs.word (e1 p hp)).trans (h1 p hp), fun j hj => (hs _ (e2 j hj)).trans (h2 j hj),
    fun j hj => (hs _ (e3 j hj)).trans (h3 j hj)⟩

theorem excl_walk {m : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) :
    (∀ p ∈ sh.saves, ∀ j < 8, ¬InRange (F sh m) 8 (F sh m + BitVec.ofNat 64 p.2 + BitVec.ofNat 64 j)) ∧
    (∀ j < 8, ¬InRange (F sh m) 8 (rspOf m + BitVec.ofNat 64 j)) ∧
    (∀ j < sh.esz * nOf m, ¬InRange (F sh m) 8 (ptrOf m + BitVec.ofNat 64 j)) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have t0 := hpre.tNw; have w0 := hpre.wNw; have tW := hpre.tW; have hsp := hpre.sp
  have hl := (rspOf m).isLt
  unfold NoWrap at t0 w0; unfold Apart at tW
  refine ⟨fun p hp j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hsv p hp
    range_omega
  · range_omega
  · range_omega

theorem excl_call {m : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, OwnB sh m b) {K : Nat} (hK : K ≤ stack + sh.D) :
    (∀ q ∈ sh.saves, ∀ j < 8, ¬((∃ b ∈ bs, InRange b.1 b.2 (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 j)) ∨
      InRange base size (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 j) ∨
      InRange (F sh m - BitVec.ofNat 64 K) K (F sh m + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 j))) ∧
    (∀ j < 8, ¬((∃ b ∈ bs, InRange b.1 b.2 (rspOf m + BitVec.ofNat 64 j)) ∨
      InRange base size (rspOf m + BitVec.ofNat 64 j) ∨
      InRange (F sh m - BitVec.ofNat 64 K) K (rspOf m + BitVec.ofNat 64 j))) ∧
    (∀ j < sh.esz * nOf m, ¬((∃ b ∈ bs, InRange b.1 b.2 (ptrOf m + BitVec.ofNat 64 j)) ∨
      InRange base size (ptrOf m + BitVec.ofNat 64 j) ∨
      InRange (F sh m - BitVec.ofNat 64 K) K (ptrOf m + BitVec.ofNat 64 j))) := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have t0 := hpre.tNw; have w0 := hpre.wNw; have tW := hpre.tW; have hsp := hpre.sp; have tG := hpre.tG
  have wG := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  have hl := (rspOf m).isLt
  have hFK : (F sh m - BitVec.ofNat 64 K).toNat = (F sh m).toNat - K := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : K < 2 ^ 64)]; omega
  unfold NoWrap at t0 w0 b0; unfold Apart at tW tG wG
  refine ⟨fun q hq j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hsv q hq
    rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, hw, -⟩ := hb b hbm
      unfold NoWrap at hn; unfold Apart at hw
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega
  · rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, hw, -⟩ := hb b hbm
      unfold NoWrap at hn; unfold Apart at hw
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega
  · rintro (⟨b, hbm, h⟩ | h | h)
    · obtain ⟨-, -, -, hn, -, -, hs⟩ := hb b hbm
      unfold NoWrap at hn; unfold Apart at hs
      revert h; range_omega
    · revert h; range_omega
    · revert h; range_omega

theorem eff_walk [Labels] {m d d' : MachineData} (hpre : Pre sh C m) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh C m B i d) {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true) :
    Eff m d' (upto sh C m (lin sh m B.ph B.v i)) (W sh m) (stack + sh.D + sh.P + 8) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  exact DropFields.Eff.keep hat.eff ((walk_same hpre hv hat hwf hm hww).mono fun q h => in_win hpre h) (hm.kept hwf)
    hm.df (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _))
    fun b hb => clear_of (own_upto hpre (lin_le hv) hb)

/-- **A cut leaf**: the next boundary. -/
theorem at_cut [Labels] {m d d' : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hat : At sh C m B i d) {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 8)) {st : Bool} (h0 : B.ph = .pre → i = 0 ∧ st = false) {B' : Bnd}
    (hr : regsOk sh S B (trOf B st) (B.ph == .loop && B'.ph == .loop && !st) B'.rv = true)
    (hd : upto sh C m (lin sh m B'.ph B'.v (nxI i st)) = upto sh C m (lin sh m B.ph B.v i)) :
    At sh C m B' (nxI i st) d' := by
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := keep3 (walk_same hpre hv hat hwf hm hww) e1 e2 e3 hat.saves hat.ret hat.store
  obtain ⟨g1, g2⟩ := regs_read hm (rd_at hat) (ew_at hpre hv hat) (fun q hq hs hn => hat.keep q hq hs hn) h0 hr
  exact ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), g1, g2, k1, k2, k3, hd ▸ eff_walk hpre hv hat hwf hm hww⟩

/-- **After a call** at RSP `F`, whose effect frees step `v` of element `i`: the next boundary. -/
theorem after_call {m d d' : MachineData} (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8)
    {i v : Nat} (hi : i < nOf m) (hv : v < sh.steps.length)
    (he : Eff m d (upto sh C m (i * sh.steps.length + v)) (W sh m) (stack + sh.D + sh.P + 8))
    (hk1 : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1)
    (hk2 : ∀ j < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j))
    (hk3 : ∀ j < sh.esz * nOf m,
      d.dmem.get? (ptrOf m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf m + BitVec.ofNat 64 j))
    {K : Nat} (hK : K ≤ stack + sh.D) (hc : Eff d d' (sblk sh C m i v) (F sh m - BitVec.ofNat 64 K) K)
    (hcs : ∀ r, calleeSaved r = true → reg d' r = reg d r) (hsp' : rspOf d' = F sh m + BitVec.ofNat 64 8)
    {B' : Bnd} (hph' : B'.ph = .loop) (hv' : B'.v = v + 1) (hreg : ∀ p ∈ B'.rv, reg d p.1 = kvVal sh m i p.2)
    (hkeep : ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ B'.rv.map Prod.fst → reg d q = reg m q)
    (hcsB : ∀ p ∈ B'.rv, calleeSaved p.1 = true) : At sh C m B' i d' := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hle := slot_le hi hv
  obtain ⟨f1, f2, f3⟩ := excl_call hpre hsv (fun b hb => own_step hpre hi hv hb) hK
  obtain ⟨g1, g2, g3⟩ := keep3 hc.2.2.1 f1 f2 f3 hk1 hk2 hk3
  refine ⟨hsp', fun p hp => (hcs p.1 (hcsB p hp)).trans (hreg p hp), fun q hq hs hn => (hcs q hq).trans
    (hkeep q hq hs hn), g1, g2, g3, ?_⟩
  rw [hph', hv']
  show Eff m d' (upto sh C m (i * sh.steps.length + (v + 1))) _ _
  rw [← Nat.add_assoc, upto_step m hv]
  exact he.trans (hc.widen (win_in hpre hK)) (hpre.wNw.mono (by omega))
    (fun b hb => clear_of (own_upto hpre (by omega) hb))
    fun b hb b2 hb2 => ⟨(dist_step hpre hi hv hb hb2).1, (own_step hpre hi hv hb2).2.2.2.1,
      (dist_step hpre hi hv hb hb2).2⟩

theorem freePre {m d : MachineData} (hpre : Pre sh C m) {o : Nat} (ho : o ≤ sh.D + sh.P + 8)
    (hr : rspOf d = W sh m + BitVec.ofNat 64 (stack + o)) (hwm : Mapped d.dmem (W sh m) (stack + sh.D + sh.P + 16))
    (hdf : d.df = false) {n : Nat} (hl : live d.dmem (reg d .rdi) = some n) (hmap : Mapped d.dmem (reg d .rdi) n)
    (hnw : NoWrap (reg d .rdi) n) (hg : Apart (reg d .rdi) n base size)
    (hw : Apart (reg d .rdi) n (W sh m) (stack + sh.D + sh.P + 16)) :
    FreePre d ∧ win d = W sh m + BitVec.ofNat 64 o := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have wg := hpre.wG; have hsp := hpre.sp
  have hl64 := (rspOf m).isLt
  unfold NoWrap at w0
  unfold Apart at wg hw
  have hrn : (rspOf d).toNat = (W sh m).toNat + stack + o := by rw [hr, toNat_add_ofNat _ _ (by omega)]; omega
  have hwin : win d = W sh m + BitVec.ofNat 64 o := by
    refine w_off hpre ?_ (by omega)
    unfold win
    rw [BitVec.toNat_sub, hrn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stack < 2 ^ 64)]
    omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_, hdf⟩, .inr ⟨n, hl, hmap, hnw, hg, ?_⟩⟩, hwin⟩
  · rw [hrn]; omega
  · rw [hwin]; exact hwm.shift (by omega)
  · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
  · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem blk_live {m d : MachineData} (hpre : Pre sh C m) {i v : Nat} (hi : i < nOf m) (hv : v < sh.steps.length)
    {b : BitVec 64 × Nat} (hb : b ∈ sblk sh C m i v)
    (he : Eff m d (upto sh C m (i * sh.steps.length + v)) (W sh m) (stack + sh.D + sh.P + 8)) :
    live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 := by
  obtain ⟨-, hl, hmap, hnw, -, -, -⟩ := own_step hpre hi hv hb
  have hle := slot_le hi hv
  exact ⟨(he.2.1 _ fun b' hb' => Ne.symm (dist_step hpre hi hv hb' hb).1).trans hl, fun j hj =>
    he.2.2.2.1 _ (notIn_any hnw (fun b' hb' => ⟨(own_upto hpre (by omega) hb').2.2.2.1,
      (dist_step hpre hi hv hb' hb).2.symm⟩) hj) (hmap j hj)⟩

omit [AllocModel] in
theorem loop_of {m : MachineData} {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i) (hph : B.ph = .loop) :
    B.v ≤ sh.steps.length ∧ i < nOf m := by rw [hph] at hv; exact hv

/-- **A `free` call leaf** on step `v`'s vector of element `i`, then the next boundary. -/
theorem at_free [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData}
    (hpre : Pre sh C m) (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hph : B.ph = .loop) (hvl : B.v < sh.steps.length) {c p : Nat}
    (hst : stepAt sh B.v = .vec c p) (hpo : p + 8 ≤ sh.esz) (hc : ewOf sh m i c ≠ 0) (hat : At sh C m B i d)
    {k jr : Nat} {S : SState} {st : MachineState}
    (hwf : (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec).WF)
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) k st
      (.call "free" jr))
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 0))
    (hdi : S.reg .rdi = some (.load 2 p 8)) {B' : Bnd} (hph' : B'.ph = .loop) (hv' : B'.v = B.v + 1)
    (hr : regsOk sh S B (trOf B false) (B.ph == .loop && Ph.loop == .loop && !false) B'.rv = true)
    (hcs : ∀ p ∈ B'.rv, calleeSaved p.1 = true) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + jr) → At sh C m B' i st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  have hi := (loop_of hv hph).2
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := keep3 (walk_same hpre hv hat hwf hm hww) e1 e2 e3 hat.saves hat.ret hat.store
  have he := eff_walk hpre hv hat hwf hm hww
  rw [hph] at he
  change Eff m _ (upto sh C m (i * sh.steps.length + B.v)) _ _ at he
  have hsb : sblk sh C m i B.v = [(ewOf sh m i p, sz m (ewOf sh m i p))] := by
    unfold sblk vblk; rw [hst]; simp only [hc, ↓reduceIte]
  have hdi' : reg st.data .rdi = ewOf sh m i p := (hm.regs .rdi _ hdi).trans (ew_at hpre hv hat hph p hpo)
  have hsp' : rspOf st.data = F sh m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hmem : (ewOf sh m i p, sz m (ewOf sh m i p)) ∈ sblk sh C m i B.v := by
    rw [hsb]; exact List.mem_singleton_self _
  obtain ⟨hp0, -, -, hnw, hg, hwp, -⟩ := own_step hpre hi hvl hmem
  obtain ⟨hl', hmap'⟩ := blk_live hpre hi hvl hmem he
  dsimp only at hl' hmap' hnw hg hwp
  rw [← hdi'] at hl' hmap' hnw hg hwp
  obtain ⟨hpreF, hwin⟩ := freePre hpre (o := sh.D) (by omega) (by rw [hsp', ← wF])
    (win_mapped hpre (by have := slot_le hi hvl; omega) he) (by rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df)
    hl' hmap' hnw hg hwp
  obtain ⟨g1, g2⟩ := regs_read hm (rd_at hat) (ew_at hpre hv hat) (fun q hq hs hn => hat.keep q hq hs hn)
    (fun h => absurd (hph.symm.trans h) (by decide)) hr
  refine call_leaf hpc hfree hpreF fun st2 hpc2 hsp2 hq => cont st2 hpc2 ?_
  have h0 : reg st.data .rdi ≠ 0 := by rw [hdi']; exact hp0
  obtain ⟨-, -, -, -, ⟨hcsF, -, -⟩⟩ := hq.2 _ hl' h0
  have hef := Eff.ofFree hq hl' h0
  have hWD : W sh m + BitVec.ofNat 64 sh.D = F sh m - BitVec.ofNat 64 stack := by
    rw [sub_off hpre (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [hwin, hdi', ← hsb, hWD] at hef
  exact after_call hpre hsv hi hvl he k1 k2 k3 (Nat.le_add_right _ _) hef hcsF (hsp2.trans (by rw [hsp'])) hph' hv'
    g1 g2 hcs

omit [AllocModel] in
theorem rsp_callIn (m : MachineData) (i : Nat) (as : List (Reg64 × Sym)) : rspOf (callIn sh m i as) = F sh m := by
  show reg (callIn sh m i as) .rsp = _
  unfold callIn
  rw [reg_setRegs]
  simp

omit [AllocModel] in
theorem reg_callIn {m d : MachineData} {i : Nat} {as : List (Reg64 × Sym)} {r : Reg64} (hr : r ∈ as.map Prod.fst)
    (hrsp : rspOf d = F sh m) (ha : ∀ a ∈ as, reg d a.1 = argVal sh m i a.2) :
    reg d r = reg (callIn sh m i as) r := by
  by_cases h : Reg64.rsp = r
  · subst h; exact hrsp.trans (rsp_callIn m i as).symm
  · unfold callIn
    rw [reg_setRegs]
    simp only [List.find?_cons, h, decide_false]
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hr
    have hs : (List.find? (fun p => decide (p.1 = a.1)) (as.map fun a => (a.1, argVal sh m i a.2))).isSome :=
      List.find?_isSome.mpr ⟨(a.1, argVal sh m i a.2), List.mem_map.mpr ⟨a, ha', rfl⟩, by simp⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    rw [hq]
    have hqm := List.mem_of_find?_eq_some hq
    have hqe := List.find?_some hq
    obtain ⟨a', ha'', rfl⟩ := List.mem_map.mp hqm
    simp only [decide_eq_true_eq] at hqe
    simp only [Option.map_some, Option.getD_some]
    rw [← hqe]; exact ha a' ha''

theorem arg_val [Labels] {m d : MachineData} (hpre : Pre sh C m) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hat : At sh C m B i d) (hph : B.ph = .loop) {ret : BitVec 64} {S : SState} {d1 : MachineData}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d1) {a : Reg64 × Sym}
    (h : argOk sh S a = true) : reg d1 a.1 = argVal sh m i a.2 := by
  obtain ⟨r, s⟩ := a
  have h1 : S.reg r = some s := by simp only [argOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  show reg d1 r = argVal sh m i s
  refine (hm.regs r _ h1).trans ?_
  have hi := (loop_of hv hph).2
  cases s with
  | load q o w =>
    have hw : q = 2 ∧ w = 8 ∧ o + 8 ≤ sh.esz := by
      simp only [argOk, Bool.and_eq_true, beq_iff_eq] at h
      have h2 := h.2
      split at h2 <;> simp_all
    obtain ⟨rfl, rfl, ho⟩ := hw
    exact ew_at hpre hv hat hph o ho
  | ptr q o =>
    have hq : q = 2 := by
      simp only [argOk, Bool.and_eq_true, beq_iff_eq] at h
      have h2 := h.2
      split at h2 <;> simp_all
    subst hq
    have hR : (R sh m B.ph i)[2]? = some (elemOf sh m i, sh.esz) := by rw [hph]; rfl
    show (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).base 2 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hR]
    rfl
  | _ => simp [argOk] at h

/-- **A callee call leaf** on step `v` of element `i`, then the next boundary. -/
theorem at_callee [Host] {m d : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hph : B.ph = .loop) (hvl : B.v < sh.steps.length) {l : Label} {as : List (Reg64 × Sym)}
    (hst : stepAt sh B.v = .call l as)
    (hspec : Spec (Labels.label l) (C B.v).Q (CPost (C B.v).K (C B.v).blk)) (hK : (C B.v).K ≤ stack + sh.D)
    (hargs : ∀ r ∈ (C B.v).args, r ∈ as.map Prod.fst) (hat : At sh C m B i d) {k jr : Nat} {S : SState}
    {st : MachineState}
    (hwf : (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec).WF)
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) k st (.call l jr))
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 0))
    (hao : ∀ a ∈ as, argOk sh S a = true) {B' : Bnd} (hph' : B'.ph = .loop) (hv' : B'.v = B.v + 1)
    (hr : regsOk sh S B (trOf B false) (B.ph == .loop && Ph.loop == .loop && !false) B'.rv = true)
    (hcs : ∀ p ∈ B'.rv, calleeSaved p.1 = true) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + jr) → At sh C m B' i st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  have hi := (loop_of hv hph).2
  have hle := slot_le hi hvl
  obtain ⟨e1, e2, e3⟩ := excl_walk hpre hsv
  obtain ⟨k1, k2, k3⟩ := keep3 (walk_same hpre hv hat hwf hm hww) e1 e2 e3 hat.saves hat.ret hat.store
  have he := eff_walk hpre hv hat hwf hm hww
  rw [hph] at he
  change Eff m _ (upto sh C m (i * sh.steps.length + B.v)) _ _ at he
  have hsb : sblk sh C m i B.v = (C B.v).blk (callIn sh m i as) := by unfold sblk; rw [hst]
  have hsp' : rspOf st.data = F sh m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hav : ∀ a ∈ as, reg st.data a.1 = argVal sh m i a.2 := fun a ha => arg_val hpre hv hat hph hm (hao a ha)
  have hcf := hpre.cfoot i hi B.v hvl l as hst
  have hwm := win_mapped hpre (by omega) he
  obtain ⟨hQ, hblk, -⟩ := (C B.v).stable (hpre.cq i hi B.v hvl l as hst) (d' := st.data)
    (hsp'.trans (rsp_callIn m i as).symm) (fun r hr => reg_callIn (hargs r hr) hsp' hav)
    (by show st.data.df = (setRegs m _).df; rw [setRegs_df, hm.df]; exact hat.eff.2.2.2.2)
    (fun x hx j hj => by
      rw [show (callIn sh m i as).dmem = m.dmem from setRegs_dmem _ _]
      obtain ⟨hxn, hxg, hxw, hxb⟩ := hcf x hx
      refine he.2.2.1 _ ?_
      rintro (⟨b, hb, h⟩ | h | h)
      · exact notIn_of_apart (hxb b hb).symm hxn (own_upto hpre (by omega) hb).2.2.2.1 hj h
      · exact notIn_of_apart hxg hxn base_nw hj h
      · exact notIn_of_apart (hxw.mono (Nat.le_refl _) (by omega)) hxn (hpre.wNw.mono (by omega)) hj h)
    (fun b hb => by
      rw [show (callIn sh m i as).dmem = m.dmem from setRegs_dmem _ _]
      rw [← hsb] at hb
      exact he.2.1 _ fun b' hb' => (dist_step hpre hi hvl hb' hb).1.symm)
    (by rw [rsp_callIn, sub_off hpre hK]; exact hwm.shift (by omega))
  obtain ⟨g1, g2⟩ := regs_read hm (rd_at hat) (ew_at hpre hv hat) (fun q hq hs hn => hat.keep q hq hs hn)
    (fun h => absurd (hph.symm.trans h) (by decide)) hr
  refine call_leaf hpc hspec hQ fun st2 hpc2 hsp2 ⟨hq, hcsF⟩ => cont st2 hpc2 ?_
  rw [hblk, ← hsb, hsp'] at hq
  exact after_call hpre hsv hi hvl he k1 k2 k3 hK hq hcsF (hsp2.trans (by rw [hsp'])) hph' hv' g1 g2 hcs

end

section
variable [AllocModel] {sh : Shape} {C : Nat → Callee}

omit [AllocModel] in
theorem lF (m : MachineData) : DropLoop.F (lsh sh) m = F sh m := rfl

variable (sh C) in
/-- The return. -/
def Ret [Host] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post sh C m st.data

/-- **A `ret` leaf**: the return, every block freed. -/
theorem ret_exit [Host] {m d : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hat : At sh C m B i d) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hwf : (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S st.data)
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 (sh.P + 8) 8).eval (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret)))
    (hex : exitOk sh S B = true) (hd : blocks sh C m = upto sh C m (lin sh m B.ph B.v i)) : Ret sh C m st := by
  obtain ⟨hpop, hk⟩ := exitOk_spec hex
  obtain ⟨hFm, -⟩ := frame_ok hpre (lin_le hv) hat.eff
  refine ⟨exit_ret (r := 1) rfl hFm (by omega) ?_ hpc, exit_rsp hm rfl hsp ?_,
    hd ▸ eff_walk hpre hv hat hwf hm hww, exit_saved hm (r := 1) rfl hFm hpop
      (fun p hp => ⟨by have := hsv p hp; show p.2 + 8 ≤ sh.P + 16; omega, hat.saves p hp⟩)
      fun q hq hn => hat.keep q hq hn (hk q hq hn)⟩
  · rw [rsp_eq]; exact word_congr hat.ret
  · rw [lF, show sh.P + 16 = sh.P + 8 + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, rsp_eq]

theorem entry_env [Labels] {m : MachineData} (hpre : Pre sh C m) :
    (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) (eS sh) m := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have sW := hpre.sW; have w0 := hpre.wNw
  unfold Apart at sW; unfold NoWrap at w0
  have hFm : Mapped m.dmem (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wMap.shift (by omega)
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hp0 : NoWrap (ptrOf m) 0 := by unfold NoWrap; have := (ptrOf m).isLt; omega
  have hab : Apart (ptrOf m) 0 (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have haa : Apart (ptrOf m) 0 (ptrOf m) 0 := by unfold Apart; omega
  refine ⟨Env.wf_of ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), hp0⟩, ⟨hFm, hFn⟩,
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), hp0⟩, trivial⟩ ?_,
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial⟩
  · refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun e he => absurd he List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · exact hab
      · rw [List.mem_singleton] at he; subst he; exact haa
    · rw [List.mem_singleton] at he; subst he; exact hab.symm
  · exact ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m)).symm

omit [AllocModel] in
theorem rd_entry [Labels] {m : MachineData} :
    ∀ s a, rd (lsh sh) (B0.ph == .loop) (affs B0.rv) 8 s = some a →
      s.eval (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) = vl (lsh sh) m 0 a :=
  DropLoop.rd_eval (Env.base_eq rfl) (fun h => absurd h (by decide))
    (fun p hp => DropLoop.src0_ok (sh := lsh sh) m p (by exact hp))
    (fun o ho => absurd ho (by show ¬(o + 8 ≤ 0); omega)) (fun c p l ho => by simp [lsh] at ho) 8

/-- **The entry's walk to a boundary**: the pushes, nothing freed. -/
theorem entry_at [Labels] {m d : MachineData} (hpre : Pre sh C m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {S : SState}
    (hm : Match (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) S d)
    (hwf : (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0).WF) (hreg : S.regions = DropLoop.regsOf (lsh sh) .pre)
    (hww : writesWithin S [(1, 8, sh.P + 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 8))
    (hsa : ∀ p ∈ sh.saves, loadSym S.mem 1 p.2 8 = .reg p.1) {st : Bool} (hst0 : st = false) {B' : Bnd}
    (hr : regsOk sh S B0 (trOf B0 st) (B0.ph == .loop && B'.ph == .loop && !st) B'.rv = true)
    (hd : upto sh C m (lin sh m B'.ph B'.v (nxI 0 st)) = []) : At sh C m B' (nxI 0 st) d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have t0 := hpre.tNw; have w0 := hpre.wNw; have tW := hpre.tW; have hsp0 := hpre.sp
  have hl := (rspOf m).isLt
  unfold NoWrap at t0 w0; unfold Apart at tW
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 8) (hi := sh.P + 8) rfl
    (hFn.mono (by omega)) (by simp)
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨g1, g2⟩ := regs_read hm rd_entry (fun h => absurd h (by decide)) (fun q _ _ _ => rfl)
    (fun _ => ⟨rfl, hst0⟩) hr
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), g1, g2, fun p hp => ?_, fun j hj => hs _ ?_,
    fun j hj => hs _ ?_, ?_⟩
  · have := hsv p hp
    show word d.dmem (DropLoop.F (lsh sh) m + BitVec.ofNat 64 p.2) = _
    rw [hm.word hwf (r := 1) (sz := sh.P + 16) (by rw [hreg]; rfl) rfl (by omega), hsa p hp]
    rfl
  · rw [lF] at hs ⊢; range_omega
  · rw [lF] at hs ⊢; range_omega
  · rw [hd]
    refine Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_)
      (hm.kept hwf) hm.df
    rw [lF, ← wF, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases Nat.eq_zero_or_pos sh.P with hp0 | hpos
    · unfold InRange at h; omega
    · exact h.widen (by omega) (hpre.wNw.mono (by omega)) hpos

/-- **The entry's return**: nothing to free. -/
theorem entry_ret [Host] {m : MachineData} (hpre : Pre sh C m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) S st.data)
    (hwf : (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0).WF) (hmem : S.mem = [])
    (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 (sh.P + 8) 8).eval (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0)))
    (hpop : popsOk S 1 [] = true) (hb : blocks sh C m = []) : Ret sh C m st := by
  have hd : st.data.dmem = m.dmem := Match.dmem_eq hm hwf hmem
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hFm : Mapped m.dmem (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wMap.shift (by omega)
  refine ⟨exit_ret (r := 1) rfl hFm (by omega) (by rw [rsp_eq]) hpc, exit_rsp hm rfl hsp ?_, ?_, ?_⟩
  · rw [lF, show sh.P + 16 = sh.P + 8 + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, rsp_eq]
  · rw [hb]
    exact Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (fun q _ => by rw [hd])
      (by rw [hd]; exact Kept.refl _) hm.df
  · exact exit_saved hm (r := 1) rfl hFm hpop (fun p hp => absurd hp List.not_mem_nil) fun q _ _ => rfl

/-- **The contract**: placed anywhere, a code whose walks pass the check frees every block, each callee's by its
contract (`free` and the callees' contracts as hypotheses). -/
theorem spec [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hok : allOk sh c jt bs = true) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      Spec (Labels.label l) (C v).Q (CPost (C v).K (C v).blk) ∧ (C v).K ≤ stack + sh.D ∧
        ∀ r ∈ (C v).args, r ∈ as.map Prod.fst) :
    Spec (Host.addrOf k) (Pre sh C) (Post sh C) := by
  intro m hpre
  obtain ⟨hoff, hbnd, ⟨lv0, hrun0, he0⟩, hbs⟩ := allOk_spec hok
  obtain ⟨hvo, hsv⟩ := offOk_spec hoff
  have main : ∀ a c' b i, 2 + nOf m * (sh.steps.length + 1) - lin2 sh m (bget bs b).ph (bget bs b).v i = a →
      bs.length - b = c' → b < bs.length → ValidP sh m (bget bs b).ph (bget bs b).v i → ∀ st : MachineState,
      st.pc = Host.addrOf (k + (bget bs b).j) → At sh C m (bget bs b) i st.data →
      Eventually (step1 Host.exe) (Ret sh C m) st := by
    intro a
    refine Nat.strongRecOn a ?_
    intro a iha c'
    refine Nat.strongRecOn c' ?_
    intro c' ihc b i ha hc hbl hv st hpc hat
    have go : ∀ t, t < bs.length → ∀ i', ValidP sh m (bget bs t).ph (bget bs t).v i' →
        (lin2 sh m (bget bs b).ph (bget bs b).v i < lin2 sh m (bget bs t).ph (bget bs t).v i' ∨
          (lin2 sh m (bget bs t).ph (bget bs t).v i' = lin2 sh m (bget bs b).ph (bget bs b).v i ∧ b < t)) →
        ∀ st2 : MachineState, st2.pc = Host.addrOf (k + (bget bs t).j) → At sh C m (bget bs t) i' st2.data →
        Eventually (step1 Host.exe) (Ret sh C m) st2 := by
      intro t ht i' hv' hlt st2 hpc2 hat2
      have hle' := lin2_le hv'
      rcases hlt with hlt | ⟨heq, hbt⟩
      · exact iha _ (by omega) _ t i' rfl rfl ht hv' st2 hpc2 hat2
      · exact ihc _ (by omega) t i' (by omega) rfl ht hv' st2 hpc2 hat2
    obtain ⟨-, -, -, hew⟩ := bndOk_spec (hbnd _ (bget_mem hbl))
    obtain ⟨lv, hrun, hlv⟩ := hbs b hbl
    obtain ⟨hwf, hm⟩ := env_ok hpre hv hew hat (Host.addrOf (k + callRet lv)).toBitVec
    refine walk_cases hp hrun hwf (fun lf hl => ?_) hpc hm fun lf hl st' ⟨hm', hcd, hst⟩ => ?_
    · cases hs : lf.stop with
      | call l i => simp only [Stop.RetOk, Env.ofMachine_ret]; rw [callRet_of hlv lf hl l i hs]
      | _ => simp only [Stop.RetOk]
    · obtain ⟨-, hww, ph', v', st0, nz, hadv, hstop⟩ := leafOk_spec (hlv lf hl)
      obtain ⟨hV', h0, hupto, hnz, -, hprog⟩ := adv_spec (C := C) hoff hv (rd_at hat) (ew_at hpre hv hat) hcd hadv
      cases hs : lf.stop with
      | «at» j =>
        obtain ⟨hnz0, hsp, ht⟩ := stop_at hstop hs
        obtain ⟨t, hbt, htl, htj, htph, htv, hrt, -⟩ := tgtOk_spec ht
        rw [hs] at hst
        refine go t htl (nxI i st0) (by rw [htph, htv]; exact hV') ?_ st' (by rw [htj]; exact hst)
          (at_cut hpre hsv hv hat hwf hm' hww hsp h0 (by rw [htph]; exact hrt)
            (by rw [htph, htv]; exact hupto hnz0))
        rw [htph, htv]
        rcases hprog with ⟨h1, h2, h3⟩ | hlt
        · subst h1 h2 h3
          exact .inr ⟨rfl, hbt (by simp)⟩
        · exact .inl hlt
      | call l jr =>
        obtain ⟨hj, hph, hvl, hph', hv', hst0, hsp, ht, hcase⟩ := stop_call hstop hs
        obtain ⟨t, -, htl, htj, htph, htv, hrt, hcsT⟩ := tgtOk_spec ht
        rw [hs, hj] at hst
        have hVt : ValidP sh m (bget bs t).ph (bget bs t).v i := by
          rw [htph, htv]; exact ⟨hvl, (loop_of hv hph).2⟩
        have hlt : lin2 sh m (bget bs b).ph (bget bs b).v i < lin2 sh m (bget bs t).ph (bget bs t).v i := by
          rw [htph, htv, hph]
          show 1 + i * (sh.steps.length + 1) + (bget bs b).v < 1 + i * (sh.steps.length + 1) + ((bget bs b).v + 1)
          omega
        rcases hcase with ⟨c0, p0, hstp, hnz1, hl, hdi⟩ | ⟨as, hstp, -, hao⟩
        · subst hl
          obtain ⟨-, -, -, -, c1, p1, hst1, -, hcap⟩ := hnz hnz1
          rw [hstp] at hst1
          injection hst1 with e1 e2
          subst e1 e2
          exact at_free hfree hpre hsv hv hph hvl hstp (hvo _ hvl c0 p0 hstp).2 hcap hat hwf hm' hst hww hsp hdi htph
            htv hrt (hcsT rfl) fun st2 hpc2 hat2 => go t htl i hVt (.inl hlt) st2 (by rw [htj, hj]; exact hpc2) hat2
        · obtain ⟨hsc, hK, hargs⟩ := hC _ hvl l as hstp
          exact at_callee hpre hsv hv hph hvl hstp hsc hK hargs hat hwf hm' hst hww hsp hao htph htv hrt (hcsT rfl)
            fun st2 hpc2 hat2 => go t htl i hVt (.inl hlt) st2 (by rw [htj, hj]; exact hpc2) hat2
      | ret a =>
        obtain ⟨hnz0, ha', hsp, hex, hpost⟩ := stop_ret hstop hs
        rw [hs, ha'] at hst
        refine .done _ (ret_exit hpre hsv hv hat hwf hm' hww hsp hst hex ?_)
        have h := hupto hnz0
        rw [hpost] at h
        exact h
      | out l => exact (stop_out hstop hs).elim
      | stuck i => exact (stop_stuck hstop hs).elim
  obtain ⟨hwf0, hm0⟩ := entry_env (C := C) hpre
  refine walk_cases (st := ⟨m, Host.addrOf k⟩) hp hrun0 hwf0 (fun lf hl => ?_) rfl hm0
    fun lf hl st ⟨hm', hcd, hst⟩ => ?_
  · obtain ⟨-, ph', v', st0, -, hcase⟩ := entryOk_spec (he0 lf hl)
    rcases hcase with ⟨j, hs, -⟩ | ⟨a, hs, -⟩ <;> simp only [hs, Stop.RetOk]
  · obtain ⟨hreg, ph', v', st0, hadv, hcase⟩ := entryOk_spec (he0 lf hl)
    obtain ⟨hV', h0, hupto, -, -, -⟩ := adv_spec (C := C) (B := B0) (i := 0) hoff ⟨rfl, rfl⟩ rd_entry
      (fun h => absurd h (by decide)) hcd hadv
    rcases hcase with ⟨j, hs, hww, hsp, hsa, ht⟩ | ⟨a, hs, hmem, ha', hsp, hpop, hpost⟩
    · obtain ⟨t, -, htl, htj, htph, htv, hrt, -⟩ := tgtOk_spec ht
      rw [hs] at hst
      exact main _ _ t (nxI 0 st0) rfl rfl htl (by rw [htph, htv]; exact hV') st (by rw [htj]; exact hst)
        (entry_at hpre hsv hm' hwf0 hreg hww hsp hsa (h0 rfl).2 (by rw [htph]; exact hrt)
          (by rw [htph, htv]; exact (hupto rfl).trans rfl))
    · rw [hs, ha'] at hst
      refine .done _ (entry_ret hpre hm' hwf0 hmem hsp hst hpop ?_)
      have h := hupto rfl
      rw [hpost] at h
      exact h.trans rfl

end

end

end X86.Pilot.DropCallLoop
