module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Ret
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Keys
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafHalf
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentKey
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentLoop
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalfLoop

/-!
# `Form::add_scaled`'s cuts as a table

`posL` lists the cuts after the entry by their place `Pos`; `node j` and `fact j` are the cut at place
`j` of the list and its facts (`nodeP`, `factP`), `μT j` its measure `μ` (Measure.lean). Past the list
no cut holds.

`Next j g st`: from cut `j` the run ends (`Done`: the return or a stop entry) or reaches a cut of smaller
measure. `to_next` takes a step's end (a cut, its facts and `μ q g'' < μ p g'`) to the table's.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

deriving instance DecidableEq for Pos

/-- The cuts after the entry, in the order of the table. -/
def posL : List Pos :=
  [.o0, .o1, .ld] ++ (List.range 8).map .lx ++ [.lt, .ac, .ed] ++ (List.range 8).map .ex ++
  [.kv, .kc1, .kc2, .kc3, .k0, .er, .er2, .sn] ++ (List.range 13).map .sk ++ (List.range 12).map .sw ++
  [.sd, .fd, .ff, .vac, .lf1, .lf2, .lw] ++ (List.range 9).map .ls ++ [.u] ++ (List.range 6).map .uf ++
  [.uh0, .uh1, .uq0] ++ (List.range 3).map .uq ++ [.uq4] ++ (List.range 8).map (fun j => .us (j + 1)) ++
  [.un0] ++ (List.range 3).map .un ++ [.un4, .un5, .un6] ++ (List.range 5).map .ui ++ [.uj0, .uj1, .uk0] ++
  (List.range 3).map .uk ++ [.uk4] ++ (List.range 5).map .rp ++ [.v, .v2]

/-- A cut by its place. -/
def nodeP : Pos → Cut2
  | .o0 => o0 | .o1 => o1 | .ld => ld | .lx j => lx j | .lt => lt | .ac => ac | .ed => ed | .ex j => ex j
  | .kv => kv | .kc1 => kc1 | .kc2 => kc2 | .kc3 => kc3 | .k0 => k0 | .er => er | .er2 => er2
  | .sn => sn 544 | .sk i => sk 544 i | .sw i => sw 544 i | .sd => sd | .fd => fd | .ff => ff
  | .vac => vac | .lf1 => lf1 | .lf2 => lf2 | .lw => lw
  | .ls j => [ls0, ls1, ls2, ls3, ls4, ls5, ls6, ls7, ls8].getD j ls0
  | .u => u | .uf j => [uf0, uf1, uf2, uf3, uf4, uf5].getD j uf0
  | .uh0 => uh0 | .uh1 => uh1 | .uq0 => uq0 | .uq j => uq j | .uq4 => uq4
  | .us j => [us1, us2, us3, us4, us5, us6, us7, us8].getD (j - 1) us1
  | .un0 => un0 | .un j => un j | .un4 => un4 | .un5 => un5 | .un6 => un6
  | .ui j => [ui0, ui1, ui2, ui3, ui4].getD j ui0
  | .uj0 => uj0 | .uj1 => uj1 | .uk0 => uk0 | .uk j => uk j | .uk4 => uk4
  | .rp j => [rp0, rp1, rp2, rp3, rp4].getD j rp0
  | .v => v | .v2 => v2

/-- The place `j` of the table. -/
def pos (j : Nat) : Pos := posL.getD j .o0

/-- The cut at place `j`. -/
def node (j : Nat) : Cut2 := nodeP (pos j)

/-- The measure at place `j`. -/
def μT (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat := μ (pos j) g

/-- A cut of the table is at its place. -/
theorem pos_idxOf {q : Pos} (h : q ∈ posL) : pos (posL.idxOf q) = q := by
  simp [pos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h),
    List.getElem_idxOf]

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- A cut's facts by its place; none past the table's. -/
def factP : Pos → (Nat → BitVec 64) → MachineData → Prop
  | .o0 => PO0 rt σ0 m0 f g tf tg | .o1 => PO1 rt σ0 m0 f g tf tg | .ld => PLd rt σ0 m0 f g tf tg
  | .lx j => PLx rt σ0 m0 f g tf tg j | .lt => PLt rt σ0 m0 f g tf tg | .ac => PAc rt σ0 m0 f g tf tg
  | .ed => PEd rt σ0 m0 f g tf tg | .ex j => PEx rt σ0 m0 f g tf tg j | .kv => PKv rt σ0 m0 f g tf tg
  | .kc1 => PKc rt σ0 m0 f g tf tg false | .kc2 => PKc rt σ0 m0 f g tf tg true
  | .kc3 => PCl rt σ0 m0 f g tf tg | .k0 => PK0 rt σ0 m0 f g tf tg
  | .er => PEr rt σ0 m0 f g tf tg false | .er2 => PEr rt σ0 m0 f g tf tg true
  | .sn => PSn rt σ0 m0 f g tf tg | .sk i => PSk rt σ0 m0 f g tf tg i | .sw i => PSw rt σ0 m0 f g tf tg i
  | .sd => PSd rt σ0 m0 f g tf tg | .fd => PFd rt σ0 m0 f g tf tg | .ff => PV rt σ0 m0 f g tf tg
  | .vac => PVac rt σ0 m0 f g tf tg | .lf1 => PLf1 rt S σ0 m0 f g tf tg | .lf2 => PLf2 rt S σ0 m0 f g tf tg
  | .lw => PLw rt S σ0 m0 f g tf tg
  | .ls j => [PLs0 rt σ0 m0 f g tf tg, PLs1 rt σ0 m0 f g tf tg false, PLs1 rt σ0 m0 f g tf tg true,
      PLs3 rt σ0 m0 f g tf tg, PLs4 rt σ0 m0 f g tf tg false, PLs4 rt σ0 m0 f g tf tg true,
      PLs6 rt S σ0 m0 f g tf tg, Split rt S σ0 m0 f g tf tg true true, PLs8 rt S σ0 m0 f g tf tg].getD j
      (fun _ _ => False)
  | .u => PU rt S σ0 m0 f g tf tg
  | .uf j => [PUf0 rt S σ0 m0 f g tf tg, PUf1 rt S σ0 m0 f g tf tg, PUf2 rt S σ0 m0 f g tf tg,
      PUf2 rt S σ0 m0 f g tf tg, PUf4 rt S σ0 m0 f g tf tg, PUf5 rt S σ0 m0 f g tf tg].getD j (fun _ _ => False)
  | .uh0 => PUh0 rt S σ0 m0 f g tf tg | .uh1 => PUh1 rt S σ0 m0 f g tf tg | .uq0 => PUq0 rt S σ0 m0 f g tf tg
  | .uq j => PUq rt S σ0 m0 f g tf tg j | .uq4 => PUq rt S σ0 m0 f g tf tg 3
  | .us j => [PUs1 rt S σ0 m0 f g tf tg, PUn rt S σ0 m0 f g tf tg, PSp rt S σ0 m0 f g tf tg false CHead,
      PSp rt S σ0 m0 f g tf tg false (CCopy false), PSp rt S σ0 m0 f g tf tg false (CCopy true),
      PSp rt S σ0 m0 f g tf tg false CMid, PSp rt S σ0 m0 f g tf tg false CMid,
      PSp rt S σ0 m0 f g tf tg false (CNew 0 fun _ _ _ _ => True)].getD (j - 1) (fun _ _ => False)
  | .un0 => PSp rt S σ0 m0 f g tf tg false (CNew 0 (EQ 0 false))
  | .un j => PSp rt S σ0 m0 f g tf tg false (CNew j (EQ j true))
  | .un4 => PSp rt S σ0 m0 f g tf tg false (CNew 3 (EQ 3 true))
  | .un5 => fun g' d => ∃ J, PSp rt S σ0 m0 f g tf tg false (CNew J (ER J false)) g' d
  | .un6 => fun g' d => ∃ J, PSp rt S σ0 m0 f g tf tg false (CNew J (ER J true)) g' d
  | .ui 0 => PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true false false false false EU0)
  | .ui 1 => PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true false true false EU1)
  | .ui 2 => PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU2)
  | .ui 3 => PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true false false EU3)
  | .ui 4 => PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU4)
  | .uj0 => fun g' d => PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + (g' 121).toNat) EJ0) g' d
  | .uj1 => fun g' d => PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + (g' 121).toNat) EJ1) g' d
  | .uk0 => fun g' d => PSp rt S σ0 m0 f g tf tg true (CHLink (g' 150).toNat EQd) g' d
  | .uk j => fun g' d => PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + j) (EQm j)) g' d
  | .uk4 => fun g' d => PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 3) (EQm 3)) g' d
  | .rp j => [PR rt S σ0 m0 f g tf tg, PRt rt S σ0 m0 f g tf tg [], PRp2 rt S σ0 m0 f g tf tg,
      PRn rt S σ0 m0 f g tf tg, PRp4 rt S σ0 m0 f g tf tg].getD j (fun _ _ => False)
  | .v => PV rt σ0 m0 f g tf tg | .v2 => PV2 rt σ0 m0 f g tf tg
  | _ => fun _ _ => False

/-- The facts at place `j`; none past the table. -/
def fact (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if j < posL.length then factP rt S σ0 m0 f g tf tg (pos j) else fun _ _ => False

/-- Past the table, no cut holds. -/
theorem fact_past {j : Nat} (hj : posL.length ≤ j) (g' : Nat → BitVec 64) (d : MachineData) :
    ¬fact rt S σ0 m0 f g tf tg j g' d := by
  unfold fact
  rw [ite_eq_right (by omega)]
  exact id

end

/-- An end by its cases. -/
theorem or_imp_of {A B R : Prop} (ha : A → R) (hb : B → R) : A ∨ B → R := fun h => h.elim ha hb

/-- An end by its witness. -/
theorem exists_imp_of {α : Sort _} {A : α → Prop} {R : Prop} (h : ∀ x, A x → R) : (∃ x, A x) → R :=
  fun ⟨x, hx⟩ => h x hx

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- A cut with facts that imply others'. -/
theorem at_facts {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
    {st : MachineState} (h : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own))
    (hp : P' g' st.data) : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P' g' st (rtRel σ0.own) :=
  { h with p := hp }

/-- **The cut at place `j`** is the cut at its place `q`, with its facts, without unfolding the table to `j`. -/
theorem at_pos {j : Nat} {q : Pos} (hj : j < posL.length) (h : pos j = q) {g' : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own)) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (nodeP q) (factP rt S σ0 m0 f g tf tg q) g' st
        (rtRel σ0.own) := by
  have e1 : node j = nodeP q := by rw [node, h]
  have e2 : fact rt S σ0 m0 f g tf tg j = factP rt S σ0 m0 f g tf tg q := by
    rw [fact, ite_eq_left hj, h]
  rw [e1, e2] at hA
  exact hA

/-- **From cut `j`**, the run ends or reaches a cut of smaller measure. -/
def Next (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (f g : FormRs) (tf tg : Option Node)
    (m0 : MachineData) (j : Nat) (g' : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 f g tf m0 st' ∨ ∃ j' g'',
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j') (fact rt S σ0 m0 f g tf tg j') g'' st'
        (rtRel σ0.own) ∧
      μT j' g'' st'.data < μT j g' st.data) st

/-- **A step's end in the table**: the cut `c` with facts `P` at the place `q`, of measure below `p`'s, the
place of cut `j`. -/
theorem to_next {j : Nat} {p q : Pos} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g' g'' : Nat → BitVec 64} {st st' : MachineState} (hμ : μ q g'' < μ p g') (hj : pos j = p)
    (hq : q ∈ posL) (hc : nodeP q = c) (hf : P g'' st'.data → factP rt S σ0 m0 f g tf tg q g'' st'.data)
    (h : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g'' st' (rtRel σ0.own)) :
    Done rt S σ0 f g tf m0 st' ∨ ∃ j' g2,
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j') (fact rt S σ0 m0 f g tf tg j') g2 st'
          (rtRel σ0.own) ∧
        μT j' g2 st'.data < μT j g' st.data := by
  refine .inr ⟨posL.idxOf q, g'', ?_, ?_⟩
  · rw [node, fact, ite_eq_left (List.idxOf_lt_length_of_mem hq), pos_idxOf hq, hc]
    exact at_facts h (hf h.p)
  · rw [μT, μT, pos_idxOf hq, hj]
    exact hμ

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
