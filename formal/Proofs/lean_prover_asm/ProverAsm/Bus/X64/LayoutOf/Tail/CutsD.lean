module

public import ProverAsm.Bus.X64.LayoutOf.Tail.CutsC
public import ProverAsm.Bus.X64.LayoutOf.Tail.Recut
public import ProverAsm.Bus.X64.LayoutOf.CountColumns
public import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Heavy

/-!
# `layout_of`, directives 442 to 584: the cuts of the loop over the tables

The code reads three arrays by the table's number, two of them in the frame. So the cuts and the walks are for the
numbers 0 to 5, `t`, one by one. `leafS` and `shape` give a walk as a function of `t`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Model.Layout
open ProverAsm.Bus.X64.LayoutOf.CountColumns (countSlices)
open ProverAsm.Bus.X64.LayoutOf.Body (veW)

set_option Elab.async false

@[expose] public section

/-! ## Walks as functions -/

/-- The state of leaf `j` of a walk. -/
def leafS (r : Option (List Leaf)) (j : Nat) : SState := ((r.getD [])[j]?.map (·.S)).getD (init [] [])

/-- The walk has these conditions and stops. -/
def shape (r : Option (List Leaf)) (l : List (List (SBool × Bool) × Stop)) : Bool :=
  decide (r.map (·.map fun x ↦ (x.conds, x.stop)) = some l)

/-! ## The constants of a table -/

/-- `GLOBAL_COLUMN_BASES`. -/
def csD : List (Label × Nat) := [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.222", 48)]

/-- The first global column of table `t`. -/
def baseT (t : Nat) : Nat := globalColumnBases.getD t 0

/-- The vtable, `count_columns`, its slice and the slice's length of table `t`. -/
def vtT (t : Nat) : Label := vtL.getD t ""
def ccT (t : Nat) : Label × Label × Nat := countSlices.getD (t - 1) ("", "", 0)

/-! ## The cuts -/

/-- `push`, `pull` and `count`: ghosts 43 to 51. -/
def hdW : List Write := ppW (.var 43) (.var 44) (.var 45) (.var 46) (.var 47) (.var 48) ++
  veW 336 (.var 49) (.var 50) (.var 51)

/-- What the loop keeps: the end of the pairs is ghost 95, their block is ghost 93. -/
def wsI : List Write := kW ++ hdW ++ trW ++ [sp 448 (.var 95), sp 176 (.lit 6), sp 384 (.var 93)]

/-- The loop's head for table `t`: its pair is at ghost 94. -/
def c442 (t : Nat) : Cut2 := mkT [] bdA 442 481 [] [(.rax, .var 94), (.rbx, .var 95), (.r15, .var 51), (.r8, .lit t),
  (.r10, .ptr 2 0), (.r12, .ptr 0 512)] [] (wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t))])

/-- The pair's words. -/
def prW : List Write := [⟨9, 0, 8, .var 100⟩, ⟨9, 8, 8, .var 101⟩, ⟨9, 16, 8, .var 102⟩, ⟨9, 24, 8, .var 103⟩,
  ⟨9, 32, 8, .var 104⟩, ⟨9, 40, 8, .var 105⟩]

def rgO (t : Nat) : List (Reg64 × Sym) := [(.rax, .ptr 9 0), (.rbx, .var 95), (.r15, .var 51), (.r8, .lit t),
  (.r10, .ptr 2 0), (.r12, .ptr 0 512)]

/-- The pair open. -/
def o442 (t : Nat) : Cut2 := mkT csD bdA 442 481 [(94, 48)] (rgO t) []
  (wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t)), ⟨8, 8 * t, 8, .lit (baseT t)⟩])
def p442 (t : Nat) : Cut2 := mkT csD bdA 442 481 [(94, 48)] (rgO t) []
  (wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t)), ⟨8, 8 * t, 8, .lit (baseT t)⟩] ++ prW)

/-- What the frame has from the start of a round on. -/
def wsR (t : Nat) (nx : Sym) : List Write := wsI ++ [sp 416 (.lit (16 * t)), sp 504 (.lit t), sp 704 (.lit t),
  sp 648 (.lit (baseT t)), sp 352 nx, sp 208 (.var 51)]

/-- The pushes added. -/
def c481 (t : Nat) : Cut2 := mkT csD bdA 481 500 [(94, 48)] [(.rbp, .ptr 0 512), (.r14, .ptr 2 0), (.r13, .ptr 0 656),
  (.r15, .ptr 0 248)] [] (wsR t (.ptr 9 48) ++ [sp 608 (.var 50), sp 480 (.var 103), sp 488 (.var 104),
    sp 496 (.var 105)])

/-- The pulls added. -/
def c500 (t : Nat) : Cut2 := mkT csD bdA 500 0 [(94, 48)] [(.rbp, .ptr 2 0), (.r12, .ptr 0 512)] []
  (wsR t (.ptr 9 48) ++ [sp 608 (.var 50)])

/-- Before the call through the vtable; ghost 110 is the vtable's slot 32. -/
def c503 (t : Nat) : Cut2 := mkT csD bdA 503 504 [] [(.rax, .label (vtT t)), (.rbp, .ptr 2 0), (.r12, .ptr 0 512)] []
  (wsR t (.var 94) ++ [sp 608 (.var 50)])

/-- The slot as a region. -/
def v503 (t : Nat) : Cut2 := plusC (c503 t) [(110, 8)] 504 [(.rsp, .ptr 0 8), (.rax, .ptr 9 (-32)), (.rbp, .ptr 2 0),
  (.r12, .ptr 0 512)] ((c503 t).words ++ [⟨9, 0, 8, .label (ccT t).1⟩]) bdA []

/-- After it: the slice's address is ghost 111, its length ghost 112. -/
def v504 (t : Nat) : Cut2 := { v503 t with
  i := 504
  ret := 0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 111), (.rdx, .var 112), (.rbp, .ptr 2 0), (.r12, .ptr 0 512)] }

def rg504 : List (Reg64 × Sym) := [(.rax, .var 111), (.rdx, .var 112), (.rbp, .ptr 2 0), (.r12, .ptr 0 512)]
def ws504 (t : Nat) : List Write := wsR t (.var 94) ++ [sp 608 (.var 50)]
def c504 (t : Nat) : Cut2 := mkT [] bdA 504 567 [] rg504 [] (ws504 t)

/-- The length of the slice. -/
def nT (t : Nat) : Nat := (ccT t).2.2

/-- A cut with the slice as the read-only region 8. -/
def mkS (t i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 :=
  let A := plusC (mkT [] bdA i ret [] [] [] []) [(111, 8 * nT t)] ret ((.rsp, .ptr 0 8) :: regs)
    ((mkT [] bdA i ret [] [] [] []).words ++ ws) bdA []
  { A with
    rs := A.rs ++ rs
    born := (List.range rs.length).map (9 + ·)
    dirty := [(0, 0, 912), (1, 0, 208)] ++ rs.mapIdx fun j r ↦ (9 + j, 0, r.2) }

/-- The slice known. -/
def s504 (t : Nat) : Cut2 := mkS t 504 567 [] [(.rax, .ptr 8 0), (.rdx, .lit (nT t)), (.rbp, .ptr 2 0),
  (.r12, .ptr 0 512)] (ws504 t)

/-- `count` grown. -/
def s567 (t : Nat) : Cut2 := mkS t 567 0 [] [(.r13, .ptr 8 0), (.r14, .lit (nT t))] (wsR t (.var 94))

/-- Before the loop over the columns. -/
def s515 (t : Nat) : Cut2 := mkS t 515 0 [] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.r15, .var 51)]
  (wsR t (.var 94) ++ [sp 608 (.var 50)])

/-- The loop over the columns: ghost 108 are done, the next block's place is ghost 113. -/
def s522 (t : Nat) : Cut2 := mkS t 522 527 [] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.rbx, .var 108),
  (.rbp, .var 113)] (ws504 t)

/-- The same with the bound that the load needs. -/
def b522 (t : Nat) : Cut2 := { s522 t with bounds := bdA ++ [(.var 108, nT t)] }

/-- After the `malloc` of a coordinate; ghost 115 is the column. -/
def s527 (t : Nat) : Cut2 := mkS t 527 1712 [] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.rbx, .var 108),
  (.rbp, .var 113), (.rax, .var 114), (.r15, .var 115)] (ws504 t)
def s529 (t : Nat) : Cut2 := mkS t 529 0 [(114, 32)] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.rbx, .var 108),
  (.rbp, .var 113), (.rax, .ptr 9 0), (.r15, .var 115)] (ws504 t)

/-- The coordinate made. -/
def s534 (t : Nat) : Cut2 := mkS t 534 544 [] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.rbx, .var 108),
  (.rbp, .var 113)] (ws504 t ++ veW 592 (.lit 1) (.var 114) (.lit 1))

/-- After `offset_coords`; ghosts 120 and 116 are the height and the rows. -/
def s544 (t : Nat) : Cut2 := mkS t 544 0 [] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.rbx, .var 108),
  (.rbp, .var 113), (.r12, .var (70 + t)), (.r15, .var 116)] (ws504 t ++ veW 248 (.var 117) (.var 118) (.var 119))
def o544 (t : Nat) : Cut2 := mkS t 544 0 [(113, 40)] [(.r13, .ptr 8 0), (.r14, .lit (nT t)), (.rbx, .var 108),
  (.rbp, .ptr 9 0), (.r12, .var (70 + t)), (.r15, .var 116)] (ws504 t ++ veW 248 (.var 117) (.var 118) (.var 119))

/-- The next round's head, the slice still a region. -/
def s442 (t : Nat) : Cut2 := mkS (t - 1) 442 0 [] [(.rax, .var 94), (.rbx, .var 95), (.r15, .var 51), (.r8, .lit t),
  (.r10, .ptr 2 0), (.r12, .ptr 0 512)] (wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t))])

/-- The end of the loop. -/
def s573 : Cut2 := mkS 5 573 580 [] [(.rdi, .var 94), (.rbx, .var 95)] wsI
def c580 : Cut2 := mkS 5 580 584 [] [] wsI
def c584 : Cut2 := mkS 5 584 0 [] [] (kW ++ hdW)

/-! ## The walks -/

def rA (t : Nat) := run code J [571, 573] (p442 t).i (p442 t).S
def rB (t : Nat) := run code J [] (c481 t).i (c481 t).S
def rC (t : Nat) := run code J [503] (c500 t).i (c500 t).S
def rD (t : Nat) := run code J [] (v503 t).i (v503 t).S
def rE (t : Nat) := run code J [515] (s504 t).i (s504 t).S
def rF (t : Nat) := run code J [515] (s567 t).i (s567 t).S
def rG (t : Nat) := run code J [522] (s515 t).i (s515 t).S
def rH (t : Nat) := run code J [] (b522 t).i (b522 t).S
def rI (t : Nat) := run code J [529] (s527 t).i (s527 t).S
def rJ (t : Nat) := run code J [534] (s529 t).i (s529 t).S
def rK (t : Nat) := run code J [] (s534 t).i (s534 t).S
def rL (t : Nat) := run code J [522, 442, 573] (o544 t).i (o544 t).S
def rM := run code J [] s573.i s573.S
def rN := run code J [584] c580.i c580.S

/-! ## The checks -/

/-- An edge between cuts with `nb` fixed regions. -/
def eN (nb : Nat) (σs : List (Nat × Sym)) (A B : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σs A B nb Sy lim && Fn.edgeCk 912 nb [1] A B σs nb lim

/-- A call. -/
def kN (nb : Nat) (σs : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (Sy : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 σs res resM A B B.rs.length Sy lim clim [] && Fn.callCk 912 nb [1] A B σs res resM Sy lim clim

def σp : List (Nat × Sym) := [(100, .load 9 0 8), (101, .load 9 8 8), (102, .load 9 16 8), (103, .load 9 24 8),
  (104, .load 9 32 8), (105, .load 9 40 8)]
def l1 : List (Nat × Nat × Nat) := [(0, 0, 912), (9, 0, 40)]

theorem kA : ∀ t < 6, kN 9 [] [] [(0, 136, 43), (0, 144, 44), (0, 152, 45)] (p442 t) (c481 t) (leafS (rA t) 2) limF
    [(0, 136, 160), (0, 248, 312)] = true := by decide +kernel
theorem kB : ∀ t < 6, kN 9 [] [] [(0, 160, 46), (0, 168, 47), (0, 176, 48)] (c481 t) (c500 t) (leafS (rB t) 0) limF
    [(0, 160, 184), (0, 248, 312)] = true := by decide +kernel
theorem kC : ∀ t < 6, eN 9 [(94, .ptr 9 48), (110, .bin .add .W64 (.label (vtT t)) (.lit 32))] (c500 t) (c503 t)
    (leafS (rC t) 0) limF = true := by decide +kernel
theorem kD : ∀ t < 6, kN 10 [] [(.rax, 111), (.rdx, 112)] [] (v503 t) (v504 t) (leafS (rD t) 0) limF [] = true := by
  decide +kernel
theorem kE0 : ∀ t < 6, kN 9 [] [] [(0, 336, 49), (0, 344, 50)] (s504 t) (s567 t) (leafS (rE t) 0) limF
    [(0, 336, 352)] = true := by decide +kernel
theorem kE1 : ∀ t < 6, eN 9 [] (s504 t) (s515 t) (leafS (rE t) 1) limF = true := by decide +kernel
theorem kF : ∀ t < 6, eN 9 [] (s567 t) (s515 t) (leafS (rF t) 0) limF = true := by decide +kernel
theorem kI : ∀ t < 6, eN 9 [] (s527 t) (s529 t) (leafS (rI t) 1) limF = true := by decide +kernel
theorem kJ : ∀ t < 6, eN 9 [(114, .ptr 9 0)] (s529 t) (s534 t) (leafS (rJ t) 0) [(0, 0, 912), (9, 0,
    32)] = true := by decide +kernel
theorem kK : ∀ t < 6, kN 9 [(116, .load 2 (8 * t) 8)] [] [(0, 248, 117), (0, 256, 118), (0, 264, 119)] (s534 t)
    (s544 t) (leafS (rK t) 0) limF [(0, 248, 272)] = true := by decide +kernel
theorem kLo : ∀ t < 6, eN 9 [] (s544 t) (o544 t) (s544 t).S [] = true := by decide +kernel
def σL : List (Nat × Sym) := [(108, .bin .add .W64 (.var 108) (.lit 1)), (113, .ptr 9 40)]
theorem kL0 : ∀ t < 6, eN 9 σL (o544 t) (s522 t) (leafS (rL t) 0) l1 = true := by decide +kernel
theorem kAo : ∀ t < 6, eN 9 [] (mkT csD bdA 442 481 [] (c442 t).regs.tail [] (wsI ++ [sp 608 (.var 50),
    sp 416 (.lit (16 * t)), ⟨8, 8 * t, 8, .lit (baseT t)⟩])) (o442 t) (mkT csD bdA 442 481 [] (c442 t).regs.tail []
    (wsI ++ [sp 608 (.var 50), sp 416 (.lit (16 * t)), ⟨8, 8 * t, 8, .lit (baseT t)⟩])).S [] = true := by
  decide +kernel
theorem kAp : ∀ t < 6, eN 9 σp (o442 t) (o442 t) (o442 t).S [] = true := by decide +kernel
theorem kM : kN 9 [] [] [] s573 c580 (leafS rM 0) limF [] = true := by decide +kernel
theorem kNf : kN 9 [] [] [] c580 c584 (leafS rN 0) limF [] = true := by decide +kernel

/-- The place of the next block of `count`. -/
def σG : List (Nat × Sym) := [(108, .lit 0), (113, .bin .add .W64 (.var 50) (.bin .mul .W64 (.bin .add .W64 (.var 51)
  (.bin .mul .W64 (.var 51) (.lit 4))) (.lit 8)))]
theorem kG : ∀ t < 6, eN 9 σG (s515 t) (s522 t) (leafS (rG t) 0) limF = true := by decide +kernel
def σH : List (Nat × Sym) := [(115, .loadx 8 0 (.bin .mul .W64 (.var 108) (.lit 8)) 8)]
theorem kH : ∀ t < 6, kN 9 σH [(.rax, 114)] [] (b522 t) (s527 t) (leafS (rH t) 0) limF [] = true := by decide +kernel
def σN : List (Nat × Sym) := [(51, .bin .add .W64 (.bin .add .W64 (.var 108) (.lit 1)) (.var 51))]
theorem kL1 : ∀ t < 5, eN 9 (σN ++ [(108, .lit 0)]) (o544 t) (s442 (t + 1)) (leafS (rL t) 1) l1 = true := by
  decide +kernel
theorem kL5 : eN 9 (σN ++ [(108, .lit 0)]) (o544 5) s573 (leafS (rL 5) 1) l1 = true := by decide +kernel

/-! ## The leaves -/

/-- `extend_trusted` and `do_reserve_and_handle::<[_; 40]>`. -/
def resLabelD : Label := match (rE 0) with
  | some (⟨_, _, .call l _⟩ :: _) => l
  | _ => ""

def cEnd : SBool := .cmp .eq .W64 (.ptr 9 0) (.var 95)
def cNil : SBool := .cmp .eq .W64 (.var 100) (.lit (2 ^ 64 - 1))
def cRoom (t : Nat) : SBool := .and (.not (.cmp .ult .W64 (.lit (nT t)) (.bin .sub .W64 (.var 49) (.var 51))))
  (.not (.cmp .eq .W64 (.lit (nT t)) (.bin .sub .W64 (.var 49) (.var 51))))
def cNul : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 114) (.var 114)) (.lit 0)
def cMore (t : Nat) : SBool := .not (.cmp .eq .W64 (.lit (nT t)) (.bin .add .W64 (.var 108) (.lit 1)))

theorem shA : ∀ t < 6, shape (rA t) [([(cEnd, true)], .at 571), ([(cNil, true), (cEnd, false)], .at 573),
    ([(cNil, false), (cEnd, false)], .call extLabel 481)] = true := by decide +kernel
theorem shB : ∀ t < 6, shape (rB t) [([], .call extLabel 500)] = true := by decide +kernel
theorem shC : ∀ t < 6, shape (rC t) [([], .at 503)] = true := by decide +kernel
theorem shD : ∀ t < 6, shape (rD t) [([], .call (ccT t).1 504)] = true := by decide +kernel
theorem shE : ∀ t < 6, shape (rE t) [([(cRoom t, true)], .call resLabelD 567), ([(cRoom t, false)],
    .at 515)] = true := by
  decide +kernel
theorem shF : ∀ t < 6, shape (rF t) [([], .at 515)] = true := by decide +kernel
theorem shG : ∀ t < 6, shape (rG t) [([], .at 522)] = true := by decide +kernel
theorem shH : ∀ t < 6, shape (rH t) [([], .call "malloc" 527)] = true := by decide +kernel
theorem shI : ∀ t < 6, shape (rI t) [([(cNul, true)], .call ProverAsm.Runtime.handleAllocErrorLabel 1712),
    ([(cNul, false)], .at 529)] = true := by decide +kernel
theorem shJ : ∀ t < 6, shape (rJ t) [([], .at 534)] = true := by decide +kernel
theorem shK : ∀ t < 6, shape (rK t) [([],
    .call ProverAsm.Bus.X64.LayoutOf.Fn.Off.offLabel 544)] = true := by decide +kernel
theorem shL : ∀ t < 5, shape (rL t) [([(cMore t, true)], .at 522), ([(cMore t, false)], .at 442)] = true := by
  decide +kernel
theorem shL5 : shape (rL 5) [([(cMore 5, true)], .at 522), ([(cMore 5, false)], .at 573)] = true := by decide +kernel
theorem shM : shape rM [([], .call dropPairsLabel 580)] = true := by decide +kernel
theorem shN : shape rN [([], .call "free" 584)] = true := by decide +kernel

/-! ## The arguments -/

/-- These registers have these values. -/
def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun q ↦ decide (S.reg q.1 = some q.2)

theorem gA : ∀ t < 6, regsAre (leafS (rA t) 2) [(.rdi, .ptr 0 136), (.rsi, .ptr 0 248)] = true := by decide +kernel
theorem gB : ∀ t < 6, regsAre (leafS (rB t) 0) [(.rdi, .ptr 0 160), (.rsi, .ptr 0 248)] = true := by decide +kernel
theorem gE : ∀ t < 6, regsAre (leafS (rE t) 0) [(.rdi, .ptr 0 336), (.rsi, .var 51), (.rdx, .lit (nT t)),
    (.rcx, .lit 8), (.r8, .lit 40)] = true := by decide +kernel
theorem gH : ∀ t < 6, regsAre (leafS (rH t) 0) [(.rdi, .lit 32)] = true := by decide +kernel
theorem gK : ∀ t < 6, regsAre (leafS (rK t) 0) [(.rdi, .ptr 0 248), (.rsi, .lit (baseT t)), (.rdx, .ptr 0 592)] =
    true := by decide +kernel
theorem gM : regsAre (leafS rM 0) [(.rsi, .bin .mul .W64 (.lit 12297829382473034411)
    (.bin .shr .W64 (.bin .sub .W64 (.var 95) (.var 94)) (.lit 4)))] = true := by decide +kernel
theorem gN : regsAre (leafS rN 0) [(.rdi, .var 93)] = true := by decide +kernel

end

public section

theorem shape1 {r : Option (List Leaf)} {c : List (SBool × Bool)} {s : Stop} (h : shape r [(c, s)] = true) :
    r = some [⟨c, leafS r 0, s⟩] := by
  obtain _ | l := r
  · exact nomatch of_decide_eq_true h
  · have h := of_decide_eq_true h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain _ | ⟨a, _ | ⟨b, l⟩⟩ := l
    · cases h
    · cases h
      rfl
    · cases h

theorem shape2 {r : Option (List Leaf)} {c c' : List (SBool × Bool)} {s s' : Stop}
    (h : shape r [(c, s), (c', s')] = true) : r = some [⟨c, leafS r 0, s⟩, ⟨c', leafS r 1, s'⟩] := by
  obtain _ | l := r
  · exact nomatch of_decide_eq_true h
  · have h := of_decide_eq_true h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨e, l⟩⟩⟩ := l
    · cases h
    · cases h
    · cases h
      rfl
    · cases h

theorem shape3 {r : Option (List Leaf)} {c c' c2 : List (SBool × Bool)} {s s' s2 : Stop}
    (h : shape r [(c, s), (c', s'), (c2, s2)] = true) :
    r = some [⟨c, leafS r 0, s⟩, ⟨c', leafS r 1, s'⟩, ⟨c2, leafS r 2, s2⟩] := by
  obtain _ | l := r
  · exact nomatch of_decide_eq_true h
  · have h := of_decide_eq_true h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩ := l
    · cases h
    · cases h
    · cases h
    · cases h
      rfl
    · cases h

theorem regs_get {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S l = true) {q : Reg64 × Sym} (hq : q ∈ l) :
    S.reg q.1 = some q.2 := of_decide_eq_true (List.all_eq_true.mp h q hq)

end

end ProverAsm.Bus.X64.LayoutOf.Tail
