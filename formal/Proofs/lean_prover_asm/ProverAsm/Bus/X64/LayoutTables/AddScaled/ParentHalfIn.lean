module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalf
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentNewQuad
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the new node's last relink, into the half

`un6` relinks the new node's child `J`: on to the next (`un5`), or, the last relinked, into the half the key goes
in (`halfN`, chosen by the side's byte, `side_sel`): its keys from the index on a slot on (`memmove`, on to `ui0`)
unless the index is its end (on to `ui3`). The half's ghosts (`HG`): the half (152), the index (132), three times
it (153), the children past it (157), its length (158), the index plus one (150).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote load_usize base_of gOf_some)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The side's choice -/

/-- The side's low byte, as `cmpb` reads it. -/
theorem low8_bytes (x : BitVec 64) : low .W8 (UnOp.apply (.bytes 0 1) .W64 x) = low .W8 x := by
  simp only [low, UnOp.apply, NativeRustcX64.Sym.bytesOf, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- The code's choice by the side's byte (131): the parent's for `i ≤ 5`, else the new node's. -/
abbrev sideS (x y : Sym) : Sym := .ite (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 131)) (.lit 0)) x y

theorem side_sel [Kraken.Labels] {env : Env} {i : Nat}
    (h : low .W8 (env.vars 131) = low .W8 (BitVec.ofNat 64 (if i ≤ 5 then 0 else 1))) (x y : Sym) :
    (sideS x y).eval env = if i ≤ 5 then x.eval env else y.eval env := by
  show (if CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 131)) (BitVec.ofNat 64 0) then _ else _) = _
  have e : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 131)) (BitVec.ofNat 64 0) = decide (i ≤ 5) := by
    show (low .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 131)) == low .W8 (BitVec.ofNat 64 0)) = _
    rw [low8_bytes, h]
    by_cases hi : i ≤ 5 <;> simp only [hi, ↓reduceIte, decide_true, decide_false] <;> decide
  rw [e]
  by_cases hi : i ≤ 5 <;> simp [hi]

/-! ## The half's numbers -/

/-- The half's numbers as the code computes them, for the index `j` and the length `L`. -/
theorem half_arith : ∀ j < 12, ∀ L < 12,
    BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (3 * j) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) ∧
    UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 L) = BitVec.ofNat 64 L ∧
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 j) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 j)) = decide (L ≤ j) ∧
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * (j + 1)) ∧
    (j ≤ L → BinOp.apply .sub .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (L - j) ∧
      BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 j)) (BitVec.ofNat 64 3) =
        BitVec.ofNat 64 (8 * (L - j)) ∧
      BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 j))
        (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L)
          (BitVec.ofNat 64 j)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * (L - j))) := by
  decide +kernel

/-- The remainder's counters at `un6`, and a child's index word. -/
theorem u6_arith : ∀ n < 8, 1 ≤ n → ∀ J < 12,
    BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) ∧
    CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (n = 1) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 J) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (J + 1) ∧
    UnOp.apply .trunc .W16 (BitVec.ofNat 64 J) = BitVec.ofNat 64 J := by
  decide +kernel

/-- Slot `j` of a node at `a`: `8 + (a + 8 · 3j)`. -/
theorem slot_at (a : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BitVec.ofNat 64 (3 * j))
      (BitVec.ofNat 64 8))) = off a (8 + 24 * j) := by
  rw [add_eq, add_eq, mul_eq, off, ← BitVec.ofNat_mul, show 3 * j * 8 = 24 * j by ring, BitVec.ofNat_add]
  ac_rfl

/-- `24 (j + 1) + (a + 8)`: the keys' `memmove`'s destination. -/
theorem slot_next (a : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * (j + 1))) (BinOp.apply .add .W64 a (BitVec.ofNat 64 8)) =
      off a (32 + 24 * j) := by
  rw [add_eq, add_eq, off, show 32 + 24 * j = 24 * (j + 1) + 8 by ring, BitVec.ofNat_add]
  ac_rfl

/-- **The slot's alias**: the key's slot (151) from the half (152) and three times the index (153). -/
theorem al_slot {gB : Nat → BitVec 64} {a : BitVec 64} {j : Nat} (h152 : gB 152 = a)
    (h153 : gB 153 = BitVec.ofNat 64 (3 * j)) (h151 : gB 151 = off a (8 + 24 * j)) :
    BinOp.apply .add .W64 (gB 152) (BinOp.apply .mul .W64 (gB 153) (BitVec.ofNat 64 8)) =
      gB 151 + BitVec.ofInt 64 (-8) := by
  rw [add_eq, mul_eq, h152, h153, h151, off, ← BitVec.ofNat_mul, show 3 * j * 8 = 24 * j by ring, BitVec.ofNat_add,
    show BitVec.ofInt 64 (-8) = -8 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

/-! ## The half's ghosts -/

/-- The half's ghosts: the half (152), the index (132), three times it (153), the children past it (157), its length
(158), the index plus one (150). -/
abbrev HG (H : Node) (j : Nat) (g' : Nat → BitVec 64) : Prop :=
  g' 152 = H.addr ∧ (g' 132).toNat = j ∧ g' 153 = BitVec.ofNat 64 (3 * j) ∧
    g' 157 = BitVec.ofNat 64 (H.keys.length - j) ∧ g' 158 = BitVec.ofNat 64 H.keys.length ∧
    g' 150 = BitVec.ofNat 64 (j + 1)

/-- `ui0`: the keys moved; the slot (151), `24 (j + 1)` (154), the values' size (155), the edges' (156). -/
abbrev EU0 : HFacts := fun H j g' =>
  HG H j g' ∧ g' 151 = off H.addr (8 + 24 * j) ∧ g' 154 = BitVec.ofNat 64 (24 * (j + 1)) ∧
    g' 155 = BitVec.ofNat 64 (24 * (H.keys.length - j)) ∧ g' 156 = BitVec.ofNat 64 (8 * (H.keys.length - j)) ∧
    j < H.keys.length

/-- `ui3`: the key at the half's end; the slot (151). -/
abbrev EU3 : HFacts := fun H j g' => HG H j g' ∧ g' 151 = off H.addr (8 + 24 * j) ∧ j = H.keys.length

/-- The ghosts `un6 → un5` sets. -/
abbrev σUn5' : List (Nat × Sym) :=
  [(148, .bin .sub .W64 (.var 148) (.lit 1)), (146, .bin .add .W64 (.var 146) (.lit 1)),
    (149, .bin .add .W64 (.bin .add .W64 (.var 130) (.bin .mul .W64 (.bin .add .W64 (.var 146) (.lit 1)) (.lit 8)))
      (.lit 544))]

/-- The half's length as the code reads it. -/
abbrev lenHS : Sym := .un (.zext .W16) .W32 (sideS (.load 6 0 2) (.load 7 0 2))

/-- Three times the index. -/
abbrev j3S : Sym := .bin .add .W64 (.var 132) (.bin .mul .W64 (.var 132) (.lit 2))

/-- The key's slot in the half. -/
abbrev slotPS : Sym := .bin .add .W64 (.lit 8)
    (.bin .add .W64 (sideS (.var 100) (.var 130)) (.bin .mul .W64 j3S (.lit 8)))

/-- The ghosts `un6 → ui3` sets. -/
abbrev σUi3 : List (Nat × Sym) :=
  [(151, slotPS), (153, j3S), (152, sideS (.var 100) (.var 130)), (158, lenHS), (157, .bin .sub .W64 lenHS (.var 132)),
    (150, .bin .add .W64 (.var 132) (.lit 1)), (159, .var 143), (160, .var 144), (161, .var 145)]

/-- `8 (L - j)` as the code computes it. -/
abbrev e8S : Sym := .bin .shl .W32 (.bin .sub .W32 lenHS (.var 132)) (.lit 3)

/-- The ghosts `un6 → ui0` sets. -/
abbrev σUi0 : List (Nat × Sym) :=
  [(150, .bin .add .W64 (.var 132) (.lit 1)), (159, .var 143), (160, .var 144), (161, .var 145), (151, slotPS),
    (152, sideS (.var 100) (.var 130)), (153, j3S),
    (154, .bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 132) (.lit 1)) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.bin .add .W64 (.var 132) (.lit 1)) (.lit 8)) (.lit 2))),
    (155, .bin .add .W64 e8S (.bin .mul .W64 e8S (.lit 2))), (156, e8S), (157, .bin .sub .W64 lenHS (.var 132)),
    (158, lenHS)]

/-- The frame words and the child's link `un6`'s leaves write. -/
abbrev limU6 : List (Nat × Nat × Nat) := [(8, 536, 538), (8, 0, 8)]

/-- The frame words `un6 → ui3` writes. -/
abbrev limU63 : List (Nat × Nat × Nat) := [(0, 224, 232), (0, 216, 224), (0, 232, 240)]

/-- The frame words `un6`'s call writes. -/
abbrev limU60 : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 24, 32), (0, 104, 112), (0, 56, 64), (0, 16, 24), (0, 248, 256), (0, 256, 264), (0, 160, 168),
    (0, 152, 160), (0, 224, 232), (0, 216, 224), (0, 232, 240)]

/-- **The half's address and length as the code reads them**, for any parent splitting with the ghosts `g`: the
side's choice of the parent (100) and the new node (130), of the parent's and the new node's length words. -/
theorem half_vals [Kraken.Labels] {env : Env} {g : Nat → BitVec 64} {p : Node} {i : Nat} {l : Node}
    (hv : ∀ j, j = 100 ∨ j = 130 ∨ j = 131 ∨ j = 132 → env.vars j = g j) (hSI : SplitI i g)
    (h100 : g 100 = p.addr) (hk : p.keys.length = 11) (he : p.edges.length = 12) (hi : i ≤ 11)
    (v6 : env.load 6 0 2 = BitVec.ofNat 64 (g 133).toNat)
    (v7 : env.load 7 0 2 = BitVec.ofNat 64 (10 - (g 133).toNat)) :
    (sideS (.var 100) (.var 130)).eval env = (halfN (g 130) p i l).addr ∧
      lenHS.eval env = BitVec.ofNat 64 (halfN (g 130) p i l).keys.length ∧
      (sideS (.load 6 0 2) (.load 7 0 2)).eval env = BitVec.ofNat 64 (halfN (g 130) p i l).keys.length ∧
      (g 132).toNat = halfIdx i := by
  obtain ⟨h133, h131, h132⟩ := hSI
  have hs : low .W8 (env.vars 131) = low .W8 (BitVec.ofNat 64 (if i ≤ 5 then 0 else 1)) := by
    rw [hv 131 (by omega)]; exact h131
  obtain ⟨ha, hl, -⟩ := half_shape hk he hi (g 130) l
  have hm := midOld_bounds i
  have hsel : (sideS (.load 6 0 2) (.load 7 0 2)).eval env = BitVec.ofNat 64 (halfN (g 130) p i l).keys.length := by
    rw [side_sel hs, hl]
    show (if i ≤ 5 then env.load 6 0 2 else env.load 7 0 2) = _
    rw [v6, v7, h133]
    split <;> rfl
  refine ⟨?_, ?_, hsel, by rw [h132]; rfl⟩
  · rw [side_sel hs, ha]
    show (if i ≤ 5 then env.vars 100 else env.vars 130) = _
    rw [hv 100 (by omega), hv 130 (by omega), h100]
  · show UnOp.apply (.zext .W16) .W32 ((sideS (.load 6 0 2) (.load 7 0 2)).eval env) = _
    rw [hsel]
    have : (halfN (g 130) p i l).keys.length < 12 := by rw [hl]; split <;> omega
    exact (half_arith 0 (by decide) _ this).2.2.1

/-- **The half's ghosts** from the code's values, `j` the index, `L` the length. -/
theorem hg_of {g'' : Nat → BitVec 64} {H : Node} {j : Nat} (hL : H.keys.length ≤ 6) (hj : j ≤ H.keys.length)
    (h152 : g'' 152 = H.addr) (h132 : (g'' 132).toNat = j)
    (h153 : g'' 153 = BinOp.apply .add .W64 (g'' 132) (BinOp.apply .mul .W64 (g'' 132) (BitVec.ofNat 64 2)))
    (h157 : g'' 157 = BinOp.apply .sub .W64 (BitVec.ofNat 64 H.keys.length) (g'' 132))
    (h158 : g'' 158 = BitVec.ofNat 64 H.keys.length)
    (h150 : g'' 150 = BinOp.apply .add .W64 (g'' 132) (BitVec.ofNat 64 1)) : HG H j g'' := by
  have e132 : g'' 132 = BitVec.ofNat 64 j := by rw [← h132, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨a3, a1, -, -, -, a6⟩ := half_arith j (by omega) H.keys.length (by omega)
  refine ⟨h152, h132, by rw [h153, e132, a3], by rw [h157, e132, (a6 hj).1], h158, by rw [h150, e132, a1]⟩

/-- A byte of a block apart from the half's is not in the half's slots from `32`. -/
theorem dst_out1 {H Y q : BitVec 64} {m j L : Nat} (hL : L ≤ 6) (hj : j ≤ L) (hnwH : NoWrap H 640) (hnwY : NoWrap Y m)
    (hap : Apart Y m H 640) (hq : InRange Y m q) : ¬InRange (off H (32 + 24 * j)) (24 * (L - j)) q := fun hr =>
  not_apart_of hq (Clone.inRange_sub hr (by omega) (by decide)) hnwY hnwH hap

/-- A byte of the half's from `176` is not in its slots from `32`. -/
theorem dst_out2 {H : BitVec 64} {j L o : Nat} (hL : L ≤ 6) (hj : j ≤ L) (ho : 176 ≤ o) (ho' : o < 640) :
    ¬InRange (off H (32 + 24 * j)) (24 * (L - j)) (H + BitVec.ofNat 64 o) :=
  Clone.not_inRange_off (by omega) (by omega) (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A leaf's writes**: the frame's and a child's link words. -/
theorem leaf_link {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
        (hS : 368 ≤ S)
    (hC : Ctx rt 368 S (xs0 m0 tf) σ0 m0) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g' st.data) Sy st'.data) {fr : List (Nat × Nat × Nat)}
    (hfr : fr.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true) {r : Nat} {cA : BitVec 64}
    (hb : (A.envAt k g' st.data).regions[r]? = some (cA, 544)) (hnw : NoWrap cA 544)
    (hw : writesWithin Sy (fr ++ [(r, 536, 538), (r, 0, 8)]) = true) :
    SameOutside st.data.dmem st'.data.dmem (fun q => scratchRet m0 S q ∨ InW cA [(0, 8), (536, 2)] q) :=
  fun a ha => hm.sameOutside_within hA.wf hw a fun h => ha (by
    rcases inLim_append.mp h with h | h
    · have hf := frame_of_lim hA (rs0_of_std hc) hS hC hfr h
      exact .inl (frame_stack hC hf.1 hf.2)
    · exact .inr (relink_lim hb hnw h))

/-- **The half's state in place**: from the slots' flags to others, the facts `E` to `E'`, memory the same. -/
theorem chalf_flags (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    {mk mv me kh kv mk' mv' me' kh' kv' : Bool} {E E' : HFacts} {d : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S mk mv me kh kv E) g' d)
    (hH : ∀ H j par kup, E H j g' → UpKey kup g' → HSide (S := S) (m0 := m0) d.dmem H j kup →
      HalfAt d.dmem H j par kup mk mv me kh kv → HalfAt d.dmem H j par kup mk' mv' me' kh' kv')
    (hE : ∀ H j, E H j g' → E' H j g') :
    PSp rt S σ0 m0 f g tf tg false (CHalf m0 S mk' mv' me' kh' kv' E') g' d :=
  chalf_step hpre hS hP (fun _ h => h) (psp_df hP) (R := fun _ => False) (fun _ _ => rfl) (fun _ _ _ _ h => h.elim)
    hH (fun _ _ => rfl) hE

end

sym_walk wUn6 := run code jt cuts un6.i un6.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The new node's child `J` relinked** (`un6`): on to the next (`un5`); the last, into the half: at its end
(`ui3`), else its keys from the index on a slot on (`memmove`, on to `ui0`). -/
theorem un6_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0) {J : Nat}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un6
      (PSp rt S σ0 m0 f g tf tg false (CNew J (ER J true))) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) un5
        (PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (ER (J + 1) false))) g'' st' (rtRel σ0.own) ∧
            μ .un5 g'' < μ .un6 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui3
        (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true false false EU3)) g'' st' (rtRel σ0.own) ∧
        μ (.ui 3) g'' < μ .un6 g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui0
        (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true false false false false EU0)) g'' st' (rtRel σ0.own) ∧
        μ (.ui 0) g'' < μ .un6 g')) st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 un6 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, -, -, -, hlen, -, hSI, -, -, -, hL, hLk, -, -, -, hRl,
    ⟨e146, h4J, hJm, e148, e149, e167, e168, hld⟩⟩ := id hP
  obtain ⟨-, hel, -⟩ := up_head hU
  replace hlen : ks.length = 11 := hlen
  replace hel : es.length = 12 := by have : es.length = ks.length + 1 := hel; omega
  have hmb := midOld_bounds i
  have g133 : (g' 133).toNat = midOld i := hSI.1
  set env := un6.envAt k g' st.data with henv
  -- the lengths' words
  have v6 : env.load 6 0 2 = BitVec.ofNat 64 (g' 133).toNat := by
    have hw := (show NodeAt st.data.dmem _ _ (Node.mk a (ks.take (midOld i)) ((es.set i l).take (midOld i + 1)))
      from hL)
    rw [NodeAt.eq_def] at hw
    refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) ?_ (by rw [g133]; omega)
    rw [base_of (show env.regions[6]? = some (g' 167, 2) from rfl), show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, e167, g100, g133]
    have := hw.2.1
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this
  have v7 : env.load 7 0 2 = BitVec.ofNat 64 (10 - (g' 133).toNat) := by
    refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) ?_ (by omega)
    rw [base_of (show env.regions[7]? = some (g' 168, 2) from rfl), show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, e168, g133]
    have := hLk.2.1
    change WordAt _ _ 2 (ks.drop (midOld i + 1)).length at this
    rwa [List.length_drop, hlen, show 11 - (midOld i + 1) = 10 - midOld i by omega] at this
  -- the child and the counters
  obtain ⟨σ, bl, sz, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hcb, hsz, hnwc, hcB, hcA⟩ :=
    new_child hpre hS hP (K := J) (cA := g' 166) fun p i l h => h.2.2.2.2.2.2.2 rfl
  have hnw : NoWrap (g' 166) 544 := by unfold NoWrap at hnwc ⊢; omega
  have hout : ∀ q, InRange (g' 166) 544 q → ∀ g'' : Nat → BitVec 64,
      Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Hp σ0 m0 g'' q := fun q hq g'' =>
    worldM_out hWM ⟨_, hcb, by unfold InRange at hq ⊢; dsimp only; omega⟩
  have r8 : env.regions[8]? = some (g' 166, 544) := rfl
  set n := 11 - midOld i - J with hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c148, c0, c146, c16⟩ := u6_arith n (by omega) hn1 J (by omega)
  have z148 : g' 148 = BitVec.ofNat 64 n := by rw [bv_nat (g' 148), e148]
  have z146 : g' 146 = BitVec.ofNat 64 J := by rw [bv_nat (g' 146), e146]
  have hwr : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data →
      (∀ t < 8, findWrite 8 (0 + t) Sy.mem = some (.var 130, t)) →
      (∀ t < 2, findWrite 8 (536 + t) Sy.mem = some (.un .trunc .W16 (.var 146), t)) →
      UsizeAt st'.data.dmem (g' 166) (g' 130).toNat ∧ WordAt st'.data.dmem (off (g' 166) 536) 2 J :=
    fun hm w0 w536 => relink_leaf hm r8 (by omega) (by
      show UnOp.apply .trunc .W16 (g' 146) = _; rw [z146, c16]) w0 w536
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUn6 ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the next child
    have hne : n ≠ 1 := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g' 148) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) =
        true := hcd.1
      rw [z148, c0] at h
      simpa using h
    have hs := leaf_link hA hc hS hC hm (fr := []) (by decide) r8 hnw (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUn5' env with hg''
    have hg : ∀ j, j ≠ 146 → j ≠ 148 → j ≠ 149 → g'' j = g' j := fun j h1 h2 h3 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; omega)
      (by unfold NewG SpG UpG at hj; omega) (by unfold NewG SpG UpG at hj; omega)
    have h146 : g'' 146 = BitVec.ofNat 64 (J + 1) := by
      show BinOp.apply .add .W64 (g' 146) (BitVec.ofNat 64 1) = _; rw [z146, c146]
    have e130 : g'' 130 = g' 130 := hg 130 (by decide) (by decide) (by decide)
    have h149 : g'' 149 = off (g'' 130) (544 + 8 * (J + 1)) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 130) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g' 146) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) = _
      rw [z146, c146, edge_at, e130]
    have hPn : PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (ER (J + 1) false)) g'' st'.data := by
      refine new_relink hpre hS hP (cA := g' 166) (fun p i l h => h.2.2.2.2.2.2.2 rfl) (hm.kept_ro hA.wf)
        ((df_leaf hm).trans hdf) hs (fun q hq => hq) hpw hjw hgN ?_
      intro p' i' cx' l' kup' r' hC'
      obtain ⟨-, -, -, -, -, -, ⟨a1, a2, a3, a4, a5, a6, a7, -⟩⟩ := hC'
      have hmb' := midOld_bounds i'
      have h148' : g'' 148 = BitVec.ofNat 64 (11 - midOld i' - J - 1) := by
        show BinOp.apply .sub .W64 (g' 148) (BitVec.ofNat 64 1) = _
        rw [bv_nat (g' 148), a4]
        exact (u6_arith _ (by omega) (by omega) J (by omega)).1
      have hJ1 : J + 1 < 11 - midOld i' := by
        have : 11 - midOld i' - J ≠ 1 := by rw [← a4, e148]; exact hne
        omega
      refine ⟨by rw [h146]; simp only [BitVec.toNat_ofNat]; omega, by omega, hJ1,
        by rw [h148', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, h149,
        by rw [hg 167 (by decide) (by decide) (by decide), a6, hg 100 (by decide) (by decide) (by decide)],
        by rw [hg 168 (by decide) (by decide) (by decide), a7, e130], fun h => by cases h⟩
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := un5) (σ := σUn5') (p := 6) (lim := limU6)
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := un5) (by decide +kernel)
        ((hg 17 (by decide) (by decide) (by decide)).trans h17) q hq)
      (child_cov r8 hnw (fun q hq => hout q hq _) (by decide +kernel) (l := [(0, 0, 368), (5, 0, 24)])
        (by decide +kernel) fun _ h => h) hPn, ?_⟩)
    · obtain ⟨p, i, l, hEp, -⟩ := new_len hPn
      obtain ⟨σ', bl', hWM', hk0', hpb', hbb', hap', hnwp', hnwb'⟩ := new_world hpre hS hPn
      have hJ' := hEp.2.2.1
      refine fresh_parts hpre hS hk0' hWM' (by decide +kernel) (L := [(149, 8), (167, 2), (168, 2)]) rfl (by decide)
        ((hg 17 (by decide) (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide) (by decide)).trans h20,
          (hg 21 (by decide) (by decide) (by decide)).trans h21⟩ ?_ ?_
      · have hmb' := midOld_bounds i
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨by decide, _, hbb', 544 + 8 * (J + 1), by dsimp only; omega, h149⟩
        · exact ⟨by decide, _, hpb', 538, by dsimp only; omega, hEp.2.2.2.2.2.1⟩
        · exact ⟨by decide, _, hbb', 538, by dsimp only; omega, hEp.2.2.2.2.2.2.1⟩
      · have hmb' := midOld_bounds i
        refine .cons ?_ (.cons ?_ (.cons (fun _ h => by simp at h) .nil))
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · show Apart (g'' 149) 8 (g'' 167) 2
            rw [h149, hEp.2.2.2.2.2.1]
            exact apart_sub hnwb' hnwp' (apart_symm hap') (by omega) (by decide) (by decide) (by decide)
          · show Apart (g'' 149) 8 (g'' 168) 2
            rw [h149, hEp.2.2.2.2.2.2.1]
            exact apart_same hnwb' (by omega) (by decide) (by decide) (by decide) (by omega)
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          show Apart (g'' 167) 2 (g'' 168) 2
          rw [hEp.2.2.2.2.2.1, hEp.2.2.2.2.2.2.1]
          exact apart_sub hnwp' hnwb' hap' (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨p, i, l, hEp, -⟩ := new_len hPn
      exact un_al rfl (base_of rfl) (base_of rfl) (base_of rfl) h146 h149 hEp.2.2.2.2.2.1 hEp.2.2.2.2.2.2.1
    · exact mu_clx rfl (hg 103 (by decide) (by decide) (by decide)) rfl rfl rfl rfl (by
        rw [h146, z146]; simp only [upC, BitVec.toNat_ofNat]; omega)
  · -- the last child: the key at the half's end
    have hn1' : n = 1 := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g' 148) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) =
        false := hcd.2.1
      rw [z148, c0] at h
      simpa using h
    have hi11 : i ≤ 11 := by have := (up_head hU).1; simp only [Node.edges] at this; omega
    obtain ⟨v152, vlen, -, v132⟩ := half_vals (env := env) (g := g') (p := .mk a ks es) (l := l) (fun _ _ => rfl) hSI
      g100 hlen hel hi11 v6 v7
    set H := halfN (g' 130) (.mk a ks es) i l with hH
    set j := halfIdx i with hj
    have hjL : j ≤ H.keys.length := (half_shape (p := .mk a ks es) hlen hel hi11 (g' 130) l).2.2.2.1
    have hL6 : H.keys.length ≤ 6 := half_len (p := .mk a ks es) hlen hel hi11 (g' 130) l
    have e132 : g' 132 = BitVec.ofNat 64 j := by rw [bv_nat (g' 132), v132]
    have hLj : H.keys.length ≤ j := by
      have h : (CmpOp.apply .ult .W64 (lenHS.eval env) (g' 132) || CmpOp.apply .eq .W64 (lenHS.eval env) (g' 132)) =
        true := hcd.1
      rw [vlen, e132, (half_arith j (by omega) H.keys.length (by omega)).2.2.2.1] at h
      simpa using h
    have hs := leaf_link hA hc hS hC hm (fr := limU63) (by decide) r8 hnw (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUi3 env with hg''
    have hg : ∀ j, j ∉ [151, 153, 152, 158, 157, 150, 159, 160, 161] → g'' j = g' j := fun j hj => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    have hgN : ∀ j, NewG j → g'' j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; simp; omega)
    have hP1 : PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (fun p i _ _ => J + 1 = 11 - midOld i)) g'' st'.data := by
      refine new_relink hpre hS hP (cA := g' 166) (fun p i l h => h.2.2.2.2.2.2.2 rfl) (hm.kept_ro hA.wf)
        ((df_leaf hm).trans hdf) hs (fun q hq => hq) hpw hjw hgN ?_
      intro p' i' cx' l' kup' r' hC'
      obtain ⟨-, -, -, -, -, -, ⟨-, -, a3, a4, -⟩⟩ := hC'
      have : 11 - midOld i' - J = 1 := by rw [← a4, e148]; exact hn1'
      show J + 1 = 11 - midOld i'
      omega
    have hgv : ∀ j, j = 100 ∨ j = 130 ∨ j = 131 ∨ j = 132 → env.vars j = g'' j := fun j hj =>
      (hg j (by simp; omega)).symm
    have e133 : g'' 133 = g' 133 := hg 133 (by decide)
    have hP2 : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S false false false false false EU3) g'' st'.data := by
      refine chalf_init hpre hS hP1 (K := J + 1) (fun p i l h => h) (fun _ _ => rfl) rfl rfl rfl ?_ rfl rfl
      intro p' i' cx' l' kup' r' _ hSI' h100' hk' he' hi'
      obtain ⟨w152, wlen, -, w132⟩ := half_vals (env := env) (g := g'') (l := l') hgv hSI' h100' hk' he' hi'
        (by rw [e133]; exact v6) (by rw [e133]; exact v7)
      have hL6' := half_len hk' he' hi' (g'' 130) l'
      have hjL' := (half_shape hk' he' hi' (g'' 130) l').2.2.2.1
      have ej : halfIdx i' = j := by rw [← w132, ← v132, hg 132 (by decide)]
      have eL : (halfN (g'' 130) p' i' l').keys.length = H.keys.length := by
        have := wlen.symm.trans vlen
        have := congrArg BitVec.toNat this
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      rw [ej]
      have h153 : g'' 153 = BitVec.ofNat 64 (3 * j) := by
        show BinOp.apply .add .W64 (g' 132) (BinOp.apply .mul .W64 (g' 132) (BitVec.ofNat 64 2)) = _
        rw [e132, (half_arith j (by omega) 0 (by decide)).1]
      refine ⟨hg_of (j := j) hL6' (by omega) w152 (by rw [← ej]; exact w132) (by rw [hg 132 (by decide)]; rfl)
        (by show BinOp.apply .sub .W64 (lenHS.eval env) (g' 132) = _; rw [wlen, hg 132 (by decide)])
        wlen (by show BinOp.apply .add .W64 (g' 132) (BitVec.ofNat 64 1) = _; rw [hg 132 (by decide)]), ?_,
        by omega⟩
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 ((sideS (.var 100) (.var 130)).eval env)
        (BinOp.apply .mul .W64 (g'' 153) (BitVec.ofNat 64 8))) = _
      rw [h153, slot_at]
      exact congrArg (off · _) w152
    have hP3 : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true false false EU3) g'' st'.data := by
      refine chalf_flags hpre hS hP2 (fun H' j' par kup' hE _ hside hHA => ?_) fun _ _ h => h
      obtain ⟨-, -, hHe', -⟩ := hside
      obtain ⟨-, -, hjL'⟩ := hE
      obtain ⟨hgap, hegap, hlen', hpar', -, -⟩ := hHA
      refine ⟨by rw [hjL']; exact gap_end (by rw [← hjL']; exact hgap), egap_end hegap (by omega), hlen', hpar',
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    obtain ⟨σ', bl', hWM', hk0', hpb', hbb', hap', hnwp', hnwb'⟩ := new_world hpre hS hP1
    have hsd : low .W8 (env.vars 131) = low .W8 (BitVec.ofNat 64 (if i ≤ 5 then 0 else 1)) := hSI.2.1
    have h152 : g'' 152 = if i ≤ 5 then g'' 100 else g'' 130 := by
      show (sideS (.var 100) (.var 130)).eval env = _
      rw [side_sel hsd, ← hgv 100 (by omega), ← hgv 130 (by omega)]; rfl
    have hHb : (g'' 152, 640) ∈ bl' := by rw [h152]; split; exacts [hpb', hbb']
    have hnwH : NoWrap (g'' 152) 640 := by rw [h152]; split; exacts [hnwp', hnwb']
    have h153 : g'' 153 = BitVec.ofNat 64 (3 * j) := by
      show BinOp.apply .add .W64 (g' 132) (BinOp.apply .mul .W64 (g' 132) (BitVec.ofNat 64 2)) = _
      rw [e132, (half_arith j (by omega) 0 (by decide)).1]
    have h151 : g'' 151 = off (g'' 152) (8 + 24 * j) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 ((sideS (.var 100) (.var 130)).eval env)
        (BinOp.apply .mul .W64 (g'' 153) (BitVec.ofNat 64 8))) = _
      rw [h153, slot_at]; rfl
    refine .done _ (.inr (.inl ⟨g'', At2.nextOut hA hm hpc (B := ui3) (σ := σUi3) (p := 6) (lim := limU63 ++ limU6)
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := ui3) (by decide +kernel)
        ((hg 17 (by decide)).trans h17) q hq)
      (child_cov r8 hnw (fun q hq => hout q hq _) (by decide +kernel) (l := [(0, 0, 368), (5, 0, 24)] ++ limU63)
        (by decide +kernel) fun _ h => h) hP3,
      mu_cl rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩))
    · refine fresh_parts hpre hS hk0' hWM' (by decide +kernel) (L := [(151, 288)]) rfl (by decide)
        ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
        ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
          (hg 21 (by decide)).trans h21⟩ ?_ (.cons (fun _ h => by simp at h) .nil)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨by decide, _, hHb, 8 + 24 * j, by dsimp only; omega, h151⟩
    · intro q hq
      simp only [ui3, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact al_slot rfl h153 h151
  · -- the last child, the key inside the half: its keys from the index on a slot on
    have hn1' : n = 1 := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g' 148) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) =
        false := hcd.2.1
      rw [z148, c0] at h
      simpa using h
    have hi11 : i ≤ 11 := by have := (up_head hU).1; simp only [Node.edges] at this; omega
    obtain ⟨v152, vlen, -, v132⟩ := half_vals (env := env) (g := g') (p := .mk a ks es) (l := l) (fun _ _ => rfl) hSI
      g100 hlen hel hi11 v6 v7
    set H := halfN (g' 130) (.mk a ks es) i l with hH
    set j := halfIdx i with hj
    set L := H.keys.length with hLdef
    have hjL : j ≤ L := (half_shape (p := .mk a ks es) hlen hel hi11 (g' 130) l).2.2.2.1
    have hL6 : L ≤ 6 := half_len (p := .mk a ks es) hlen hel hi11 (g' 130) l
    have e132 : g' 132 = BitVec.ofNat 64 j := by rw [bv_nat (g' 132), v132]
    obtain ⟨a3, a1, -, acmp, a24, a6⟩ := half_arith j (by omega) L (by omega)
    have hjl : j < L := by
      have h : (CmpOp.apply .ult .W64 (lenHS.eval env) (g' 132) || CmpOp.apply .eq .W64 (lenHS.eval env) (g' 132)) =
        false := hcd.1
      rw [vlen, e132, acmp] at h
      simpa using h
    obtain ⟨a6s, a68, a624⟩ := a6 hjL
    have hs := leaf_link hA hc hS hC hm (fr := limU60) (by decide) r8 hnw (by decide +kernel)
    obtain ⟨hpw, hjw⟩ := hwr hm (by decide +kernel) (by decide +kernel)
    set gq := gOf σUi0 env with hgq
    have hg : ∀ j, j ∉ [150, 159, 160, 161, 151, 152, 153, 154, 155, 156, 157, 158] → gq j = g' j := fun j hj => by
      rw [hgq, gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    have hgN : ∀ j, NewG j → gq j = g' j := fun j hj => hg j (by unfold NewG SpG UpG at hj; simp; omega)
    have hgC : ∀ st2 : MachineState, gC σUi0 [] [] env st2.data = gq := fun st2 => funext fun j =>
      gC_gok σUi0 [] [] env st2.data j (by simp [exOf])
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hP1 : PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) (fun p i _ _ => J + 1 = 11 - midOld i)) gq st1.data := by
      refine new_relink hpre hS hP (cA := g' 166) (fun p i l h => h.2.2.2.2.2.2.2 rfl) hk1
        ((df_leaf hm).trans hdf) hs (fun q hq => hq) hpw hjw hgN ?_
      intro p' i' cx' l' kup' r' hC'
      obtain ⟨-, -, -, -, -, -, ⟨-, -, a3', a4', -⟩⟩ := hC'
      have : 11 - midOld i' - J = 1 := by rw [← a4', e148]; exact hn1'
      show J + 1 = 11 - midOld i'
      omega
    have hgv : ∀ j, j = 100 ∨ j = 130 ∨ j = 131 ∨ j = 132 → env.vars j = gq j := fun j hj =>
      (hg j (by simp; omega)).symm
    have e133 : gq 133 = g' 133 := hg 133 (by decide)
    have h153 : gq 153 = BitVec.ofNat 64 (3 * j) := by
      show BinOp.apply .add .W64 (g' 132) (BinOp.apply .mul .W64 (g' 132) (BitVec.ofNat 64 2)) = _
      rw [e132, a3]
    have h154 : gq 154 = BitVec.ofNat 64 (24 * (j + 1)) := by
      show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 132) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 132)
          (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
      rw [e132, a1, a24]
    have h156 : gq 156 = BitVec.ofNat 64 (8 * (L - j)) := by
      show BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (lenHS.eval env) (g' 132)) (BitVec.ofNat 64 3) = _
      rw [vlen, e132, a68]
    have h155 : gq 155 = BitVec.ofNat 64 (24 * (L - j)) := by
      show BinOp.apply .add .W64 (e8S.eval env) (BinOp.apply .mul .W64 (e8S.eval env) (BitVec.ofNat 64 2)) = _
      show BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (lenHS.eval env) (g' 132))
        (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (lenHS.eval env)
          (g' 132)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
      rw [vlen, e132, a624]
    have hP2 : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S false false false false false EU0) gq st1.data := by
      refine chalf_init hpre hS hP1 (K := J + 1) (fun p i l h => h) (fun _ _ => rfl) rfl rfl rfl ?_ rfl rfl
      intro p' i' cx' l' kup' r' _ hSI' h100' hk' he' hi'
      obtain ⟨w152, wlen, -, w132⟩ := half_vals (env := env) (g := gq) (l := l') hgv hSI' h100' hk' he' hi'
        (by rw [e133]; exact v6) (by rw [e133]; exact v7)
      have hL6' := half_len hk' he' hi' (gq 130) l'
      have ej : halfIdx i' = j := by rw [← w132, ← v132, hg 132 (by decide)]
      have eL : (halfN (gq 130) p' i' l').keys.length = L := by
        have := wlen.symm.trans vlen
        have := congrArg BitVec.toNat this
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      rw [ej]
      refine ⟨hg_of (j := j) hL6' (by omega) w152 (by rw [← ej]; exact w132) (by rw [hg 132 (by decide)]; rfl)
        (by show BinOp.apply .sub .W64 (lenHS.eval env) (g' 132) = _; rw [wlen, hg 132 (by decide)])
        wlen (by show BinOp.apply .add .W64 (g' 132) (BitVec.ofNat 64 1) = _; rw [hg 132 (by decide)]), ?_, h154,
        by rw [eL]; exact h155, by rw [eL]; exact h156, by omega⟩
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 ((sideS (.var 100) (.var 130)).eval env)
        (BinOp.apply .mul .W64 (gq 153) (BitVec.ofNat 64 8))) = _
      rw [h153, slot_at]
      exact congrArg (off · _) w152
    -- the half's block
    have hsd : low .W8 (env.vars 131) = low .W8 (BitVec.ofNat 64 (if i ≤ 5 then 0 else 1)) := hSI.2.1
    have hHa : H.addr = if i ≤ 5 then g' 100 else g' 130 := by
      rw [← v152, side_sel hsd]; rfl
    have hHb : (H.addr, 640) ∈ bl := by rw [hHa]; split; exacts [hpb, hbb]
    have hnwH : NoWrap H.addr 640 := by rw [hHa]; split; exacts [hnwp, hnwb]
    have hnwH' := hnwH
    unfold NoWrap at hnwH'
    have hwb : ∀ x < 640, (st1.data.dmem.get? (H.addr + BitVec.ofNat 64 x)).isSome ∧
        ¬scratchRet m0 S (H.addr + BitVec.ofNat 64 x) := fun x hx => by
      have := worldM_byte hpre hS hk0 hWM (.inr ⟨_, hHb, Clone.inRange_add hx⟩)
      exact ⟨hk1 _ this.1, this.2.2⟩
    have hrsp := rsp_leaf hA hc hm (by decide +kernel)
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0.trans hk1
    have hslot : slotPS.eval env = off H.addr (8 + 24 * j) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 ((sideS (.var 100) (.var 130)).eval env)
        (BinOp.apply .mul .W64 (j3S.eval env) (BitVec.ofNat 64 8))) = _
      rw [show j3S.eval env = BitVec.ofNat 64 (3 * j) from h153, slot_at, v152]
    have hrdi : reg st1.data .rdi = off H.addr (32 + 24 * j) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.bin .add .W64 (.bin .mul .W64
        (.bin .add .W64 (.var 132) (.lit 1)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .add .W64 (.var 132)
          (.lit 1)) (.lit 8)) (.lit 2))) (sideS (.bin .add .W64 (.var 100) (.lit 8)) (.bin .add .W64 (.var 130)
            (.lit 8)))) (by decide +kernel)]
      show BinOp.apply .add .W64 (gq 154) ((sideS (.bin .add .W64 (.var 100) (.lit 8))
        (.bin .add .W64 (.var 130) (.lit 8))).eval env) = _
      rw [h154, side_sel hsd]
      have e8 : (if i ≤ 5 then (Sym.bin .add .W64 (.var 100) (.lit 8)).eval env
          else (Sym.bin .add .W64 (.var 130) (.lit 8)).eval env) = BinOp.apply .add .W64 H.addr (BitVec.ofNat 64 8) :=
              by
        rw [hHa]; split <;> rfl
      rw [e8, slot_next]
    have hrsi : reg st1.data .rsi = off H.addr (8 + 24 * j) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi slotPS (by decide +kernel)]; exact hslot
    have hrdx : (reg st1.data .rdx).toNat = 24 * (L - j) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 e8S (.bin .mul .W64 e8S (.lit 2)))
        (by decide +kernel)]
      show (gq 155).toNat = _
      rw [h155, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
      ⟨memmove_pre hpre hS hSr hk01 hrsp hnwH hwb (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
        (df_leaf hm).trans hdf⟩
    have hdst : ∀ q, InRange (off H.addr (32 + 24 * j)) (24 * (L - j)) q → InRange H.addr 640 q := fun q h =>
      Clone.inRange_sub h (by omega) (by decide)
    have hsplit : ∀ qq ∈ un6.dirty ++ (limU60 ++ limU6) ++ [], (qq.1 = 8 ∧ qq.2.2 ≤ 544) ∨
        qq ∈ ([(0, 0, 368), (5, 0, 24)] ++ limU60 : List (Nat × Nat × Nat)) := by decide +kernel
    refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := ui0) (σ := σUi0) (res := []) (resM := []) (p := 6)
      (lim := limU60 ++ limU6) (clim := []) (cp := [])
      (Rc := fun q => scratch st1.data Sr q ∨ InRange (off H.addr (32 + 24 * j)) (24 * (L - j)) q)
      (by decide +kernel) ?_) fun st2 h => .inr (.inr ⟨_, h, by
        rw [hgC st2]; exact mu_cl (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩)
    intro st2 ⟨hq, hdf2⟩
    obtain ⟨hby, hs12, hk12, hsv⟩ :=
      memmove_post hpre hS hSr hrsp (fun x hx => (hwb x hx).2) (by omega) hrdi hrsi hrdx hq
    rw [hgC st2]
    -- the half with its keys moved
    have hP3 : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true false false false false EU0) gq st2.data := by
      refine chalf_step hpre hS hP2 hk12 hdf2 hs12 (fun H' j' hE' q hq => ?_) (fun H' j' par kup' hE' _ hside hHA => ?_)
        (fun _ _ => rfl) fun _ _ h => h
      · rcases hq with h | h
        · exact .inl (callee_out hC hSr hrsp h).2.2
        · exact .inr (by rw [← hE'.1.1]; rw [show gq 152 = H.addr from v152]; exact hdst q h)
      · have hHa' : H'.addr = H.addr := by rw [← hE'.1.1]; exact v152
        have hj' : j' = j := by rw [← hE'.1.2.1]; show (g' 132).toNat = _; exact v132
        subst hj'
        obtain ⟨hL6', hjL', hel', hnwH'', hmapH, hbufH, -, -⟩ := hside
        have hL' : H'.keys.length = L := by
          have := hE'.1.2.2.2.2.1
          rw [show gq 158 = lenHS.eval env from rfl, vlen] at this
          have := congrArg BitVec.toNat this
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          exact this.symm
        obtain ⟨hgap, hegap, hlen', hpar', -, -⟩ := hHA
        have hby' := hby
        rw [← hHa', ← hL'] at hby'
        have hs12' := hs12
        rw [← hHa', ← hL'] at hs12'
        have hscr : ∀ q, scratch st1.data Sr q → ¬scratchRet m0 S q → False := fun q h h' =>
          h' (callee_out hC hSr hrsp h).2.2
        have hgap2 := gap_keys (by omega) hjL' hgap hby' hs12' (fun q hq => hq.elim
          (fun h => .inr fun h' => h'.elim (fun h1 => hscr q h (hmapH q (by unfold InRange at h1 ⊢; omega)).2)
            fun h2 => hscr q h (hbufH q h2).2) .inl) fun q h h' => (hbufH q h).1 (by unfold InRange at h' ⊢; omega)
        have hkeep : ∀ x t, x + t < 640 → (x + t < 32 + 24 * j ∨ 32 + 24 * H'.keys.length ≤ x + t) →
            ¬(scratch st1.data Sr (off H'.addr x + BitVec.ofNat 64 t) ∨
              InRange (off H'.addr (32 + 24 * j)) (24 * (H'.keys.length - j)) (off H'.addr x + BitVec.ofNat 64 t)) := by
          intro x t h1 h2 h
          rw [off, addr_add] at h
          rcases h with h | h
          · exact hscr _ h (hmapH _ (Clone.inRange_add h1)).2
          · rw [off] at h
            exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
        refine ⟨hgap2, fun e he => Clone.usizeAt_congr hs12' (hegap e he) fun t ht => ?_,
          Clone.wordAt_congr hs12' hlen' fun t ht => hkeep 538 t (by omega) (.inr (by omega)),
          parAt_congr hpar' hs12' (fun t ht => by
            have := hkeep 0 t (by omega) (.inl (by omega)); rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl,
              BitVec.add_zero] at this) (fun t ht => hkeep 536 t (by omega) (.inr (by omega))),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rw [slot_false]
        exact hkeep (544 + 8 * e) t (by omega) (.inr (by omega))
    -- the call's effect
    have hhs : SameOutside st.data.dmem st2.data.dmem (fun q => InRegions bl q ∨ scratchRet m0 S q) :=
      (hs.trans hs12).mono fun q hq => by
        rcases hq with (h | h) | (h | h)
        · exact .inr h
        · refine .inl ⟨_, hcb, ?_⟩
          have : InRange (g' 166) 544 q := by
            by_contra hc'
            exact Clone.not_inW_out (n := 544) (by decide) (by decide) hc' h
          exact Nat.lt_of_lt_of_le this hsz
        · exact .inr (callee_out hC hSr hrsp h).2.2
        · exact .inl ⟨_, hHb, hdst q h⟩
    have hWM2 := worldM_frame hpre hS hk0 hWM (hk1.trans hk12) hdf2 hhs fun q hq => hq.elim .inl (.inr ∘ .inl)
    have hk02 : KeptRel (rtRel σ0.own) m0.dmem st2.data.dmem := hk01.trans hk12
    have h151 : gq 151 = off H.addr (8 + 24 * j) := hslot
    refine ⟨⟨hs12.mono fun q hq => .inr (.inl hq),
        fun q hq => hq.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
          (worldM_out hWM ⟨_, hHb, hdst q h⟩ (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
        fun r b' sz' hr t ht hrc => ?_, Kept.toRel hk12, hsv⟩,
      (fun c hc => by cases hc), ?_, ?_, (fun q hq => by cases hq), ?_, hP3⟩
    · have hr9 : r < 9 := by
        have := regions_lt (B := un6.toCut) (g' := g') hr
        have : un6.rs.length = 9 := rfl
        omega
      have hscr : ∀ x, InRegions bl x → ¬scratch st1.data Sr x := fun x hx h =>
        (worldM_byte hpre hS hk0 hWM (.inr hx)).2.2 (callee_out hC hSr hrsp h).2.2
      rcases Nat.lt_or_ge r 6 with hr6 | hr6
      · rcases hrc with h | h
        · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr ht h
        · exact worldM_not_std hpre hS hA hc hk0 hWM hr6 hr ht ⟨_, hHb, hdst _ h⟩
      · have hp6 : g' 167 = g' 100 + BitVec.ofNat 64 538 := by rw [e167, off]
        have hp7 : g' 168 = g' 130 + BitVec.ofNat 64 538 := by rw [e168, off]
        obtain rfl | rfl | rfl : r = 6 ∨ r = 7 ∨ r = 8 := by omega
        · rw [show (un6.envAt k g' st.data).regions[6]? = some (g' 167, 2) from rfl, Option.some.injEq,
            Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rw [hp6, addr_add] at hrc
          rcases hrc with h | h
          · exact hscr _ ⟨_, hpb, Clone.inRange_add (by omega)⟩ h
          · by_cases h5 : i ≤ 5
            · rw [show g' 100 = H.addr by rw [hHa]; simp [h5]] at h
              exact dst_out2 hL6 hjL (by omega) (by omega) h
            · rw [hHa] at h; simp only [h5, ↓reduceIte] at h
              exact dst_out1 hL6 hjL hnwb hnwp hap (Clone.inRange_add (by omega)) h
        · rw [show (un6.envAt k g' st.data).regions[7]? = some (g' 168, 2) from rfl, Option.some.injEq,
            Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rw [hp7, addr_add] at hrc
          rcases hrc with h | h
          · exact hscr _ ⟨_, hbb, Clone.inRange_add (by omega)⟩ h
          · by_cases h5 : i ≤ 5
            · rw [hHa] at h; simp only [h5, ↓reduceIte] at h
              exact dst_out1 hL6 hjL hnwp hnwb (apart_symm hap) (Clone.inRange_add (by omega)) h
            · rw [show g' 130 = H.addr by rw [hHa]; simp [h5]] at h
              exact dst_out2 hL6 hjL (by omega) (by omega) h
        · rw [r8, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          have hin : InRange (g' 166) sz (g' 166 + BitVec.ofNat 64 t) := Clone.inRange_add (by omega)
          rcases hrc with h | h
          · exact hscr _ ⟨_, hcb, hin⟩ h
          · by_cases h5 : i ≤ 5
            · rw [hHa] at h; simp only [h5, ↓reduceIte] at h
              exact dst_out1 hL6 hjL hnwp hnwc hcA hin h
            · rw [hHa] at h; simp only [h5, ↓reduceIte] at h
              exact dst_out1 hL6 hjL hnwb hnwc hcB hin h
    · refine fresh_parts hpre hS hk02 hWM2 (by decide +kernel) (L := [(151, 288)]) rfl (by decide)
        ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
        ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
          (hg 21 (by decide)).trans h21⟩ ?_ (.cons (fun _ h => by simp at h) .nil)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨by decide, _, hHb, 8 + 24 * j, by dsimp only; omega, h151⟩
    · intro q hq
      simp only [ui0, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show gq 151 = (ui0.envAt k gq st2.data).base 6 + BitVec.ofInt 64 0
      rw [base_of rfl]
      exact (BitVec.add_zero _).symm
    · rintro q (⟨qq, hq, b', sz', hb', h1, h2⟩ | h')
      · rcases hsplit qq hq with hq' | hq'
        · exact (hout q (child_range r8 hnw hq' hb' h1 h2) gq).elim (fun h => .inr (.inr (.inl h))) (.inr ∘ .inl)
        · exact .inl (covered_all (σ := σUi0) (ex := exOf [] []) (fun _ _ => rfl) (by decide +kernel)
            ⟨qq, hq', b', sz', hb', h1, h2⟩)
      · exact .inr (.inl h')

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
