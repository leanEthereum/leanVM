module

public import ProverAsm.Bus.X64.FoldWindow.St2

/-!
# `fold_scalar`'s window: the slot's stream copy, its head

The slot's `L = 24 · s` bytes (ghost 44 its scalars `s`) go from the stage to the output at the slot
(ghost 43) in three parts: `memcpy` of the head (ghost 103, `hd`: the bytes to the output's next
64-byte boundary, at most `L`), a loop of 64-byte stores while they fit (ghost 108, the bytes after
the head rounded down to 64), `memcpy` of the rest. Along the copy (`QK`) the output's first `c` bytes
at the slot are the stage's (`Copied` of the memory with itself), the stage and the rows done kept.

`c328_step`: the head's `memcpy`, to `c348`. `c348_step`: to the loop (`c360`, its 64 bytes at the
offset ghost 107 regions 12 and 13) or, with no 64 bytes after the head, to the rest (`c55`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 and64 ult64)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- The slot's head: its bytes to the output's next 64-byte boundary, at most the slot's. -/
def hd (g : Nat → BitVec 64) : Nat := min (24 * (g 44).toNat) ((64 - (g 43).toNat % 64) % 64)

/-- **Along the slot's copy**: its rows staged whole, the head (ghost 103) and the bytes after it
(104), the output's first `c` bytes at the slot the stage's. -/
structure QK (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (k0 : Nat) (g : Nat → BitVec 64) (d : MachineData) (c : Nat) : Prop where
  qc : QC n id values r base m0 k0 (flag (g 102)) g d
  h103 : (g 103).toNat = hd g
  h104 : (g 104).toNat = 24 * (g 44).toNat - hd g
  cp : Copied d.dmem d.dmem (g 43) (g 17 + BitVec.ofNat 64 96) c
  cle : c ≤ 24 * (g 44).toNat

/-- After the head's `memcpy` (`c348`). -/
def Q348 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0, QK n id values r base m0 k0 g d (g 103).toNat

/-- The bytes after the head, rounded down to 64: the loop's (ghost 108). -/
def Q108 (g : Nat → BitVec 64) : Prop := (g 108).toNat = (g 104).toNat - (g 104).toNat % 64

/-- The loop (`c360`) at offset `o` (ghost 107): `o` more bytes copied, 64 more left to the loop's
end; the destination's 64 bytes at `o` (region 12, ghost 105) and the stage's (region 13, 106), and
the registers RCX, RDX, RSI (ghosts 109, 110, 111) that address them. -/
def Q360 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0, QK n id values r base m0 k0 g d ((g 103).toNat + (g 107).toNat) ∧ Q108 g ∧ (g 107).toNat % 64 = 0 ∧
    (g 107).toNat + 64 ≤ (g 108).toNat ∧ g 109 + g 107 = g 105 ∧ g 111 + g 107 = g 105 + 32#64 ∧
    g 110 + g 107 = g 106 + 32#64 ∧ (g 105).toNat = (g 43).toNat + (g 103).toNat + (g 107).toNat ∧
    (g 106).toNat = (g 17).toNat + 96 + (g 103).toNat + (g 107).toNat

/-- At the rest's `memcpy` (`c55`): the head and the loop's bytes copied. -/
def Q55 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0, QK n id values r base m0 k0 g d ((g 103).toNat + (g 108).toNat) ∧ Q108 g

/-- The kinds of `c360`'s regions: `rs1`'s, the output's 64 bytes, the stage's. -/
def ksL : List Kd := ks1 ++ [.out, .frm]

end

public section

theorem c360_kinds : kindsOk c360 ksL 12 = true := by decide +kernel

/-! ## The executor's arithmetic -/

theorem and64' (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp [BinOp.apply, low, ext]

theorem or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp [BinOp.apply, low, ext]

/-- The slot's bytes, as the code computes them from its scalars: `24 s`. -/
theorem slotB_lit : ∀ a < 9, (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat =
    24 * a := by decide

theorem slotB {s : BitVec 64} (hs : s.toNat ≤ 8) :
    (BinOp.apply .add .W64 (BinOp.apply .shl .W64 s (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 s (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat =
    24 * s.toNat := by
  have := slotB_lit s.toNat (by omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The bytes to the next 64-byte boundary. -/
theorem gap_toNat {x : BitVec 64} (h8 : x.toNat % 8 = 0) (hx : x.toNat + 64 ≤ 2 ^ 64) :
    (BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 x (BitVec.ofNat 64 56))
      (BitVec.ofNat 64 18446744073709551552)) x).toNat = (64 - x.toNat % 64) % 64 := by
  have e1 : (x + BitVec.ofNat 64 56).toNat = x.toNat + 56 := toNat_add_ofNat _ _ (by omega)
  have e2 := ProductsInto.and_neg64 (x + BitVec.ofNat 64 56)
  rw [e1] at e2
  rw [sub64, and64', add64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e2]; omega), e2]
  omega

/-- The bytes after the head, rounded down to 64. -/
theorem m64_toNat (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551552)).toNat = x.toNat - x.toNat % 64 := by
  rw [and64']; exact ProductsInto.and_neg64 x

/-- The rest's bytes: `& 56` of a multiple of 8. -/
theorem and56 {x : BitVec 64} (h8 : x.toNat % 8 = 0) :
    (BinOp.apply .and .W32 x (BitVec.ofNat 64 56)).toNat = x.toNat % 64 := by
  have h1 : ∀ w < 64, w % 8 = 0 → w &&& 56 = w := by decide
  have e : (BinOp.apply .and .W32 x (BitVec.ofNat 64 56)).toNat = x.toNat % 2 ^ 32 &&& 56 := by
    show (ext .W32 (low .W32 x &&& low .W32 (BitVec.ofNat 64 56))).toNat = _
    rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low]
    simp only [Width.bits, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  rw [e, show (56 : Nat) = 63 &&& 56 from rfl, ← Nat.and_assoc, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, h1 _ (Nat.mod_lt _ (by decide)) (by omega)]
  omega

/-- The loop's bytes and the head's, or-ed: their sum. -/
theorem or_add {x y : BitVec 64} (hx64 : x.toNat % 64 = 0) (hy : y.toNat < 64) :
    (BinOp.apply .or .W64 x y).toNat = x.toNat + y.toNat := by
  have ex : x.toNat = (x.toNat / 64) <<< 6 := by rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 6 = 64 from rfl]; omega
  rw [or64, BitVec.toNat_or, ex, ← Nat.shiftLeft_add_eq_or_of_lt (show y.toNat < 2 ^ 6 by omega), ← ex]

/-- **Scalars copied**: the bytes at `a` the copy of those at `b`. -/
theorem esAt_copied {d : DataMem} {a b : BitVec 64} {xs : List E} (h : EsAt d b xs)
    (hc : Copied d d a b (24 * xs.length)) (hnw : NoWrap a (24 * xs.length)) : EsAt d a xs :=
  ⟨hnw, fun i hi => by
    rw [hc i (by rw [LayoutTables.esBytes_length] at hi; exact hi)]
    exact h.2 i hi⟩

/-- A slot's scalars: four or eight. -/
theorem Sl.four {n : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {k0 : Nat} (h : Sl n m0 g k0) :
    (g 44).toNat = 4 ∨ (g 44).toNat = 8 := by
  have := h.sz; have := h.lt; omega

/-- **The slot's ghosts kept** keep `QC`. -/
theorem QC.congr {n : Nat} {id : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat} {m0 : MachineData}
    {k0 fl : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h : QC n id values r base m0 k0 fl g d)
    (he : ∀ i ∈ sG ++ itG, g' i = g i) : QC n id values r base m0 k0 fl g' d := by
  have e : ∀ i ∈ sG, g' i = g i := fun i hi => he i (by simp [hi])
  simp only [sG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e17, e25, e26, e32, e33, e43, e44, e45, e46, e112, e113⟩ := e
  obtain ⟨b1, ⟨lt, a, sz, left, next⟩, done, staged, it⟩ := h
  have hb1s : ∀ i ∈ b1G, i ∈ sG ++ itG := by decide
  refine ⟨b1.congr fun i hi => he i (hb1s i hi), ⟨lt, by rw [e43]; exact a, by rw [e44]; exact sz,
    by rw [e33, e44]; exact left, by rw [e32, e43, e44]; exact next⟩, done, by unfold Staged; rw [e17, e44]; exact staged,
    by rw [e44]; exact it.congr fun i hi => he i (List.mem_append_right _ hi)⟩

/-- **QK's ghosts kept** keep it. -/
theorem QK.congr {n : Nat} {id : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat} {m0 : MachineData}
    {k0 c : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h : QK n id values r base m0 k0 g d c)
    (he : ∀ i ∈ sG ++ itG ++ [102, 103, 104], g' i = g i) : QK n id values r base m0 k0 g' d c := by
  have e : ∀ i ∈ sG ++ itG, g' i = g i := fun i hi => he i (List.mem_append_left _ hi)
  have e17 := he 17 (by decide)
  have e43 := he 43 (by decide)
  have e44 := he 44 (by decide)
  obtain ⟨qc, h103, h104, cp, cle⟩ := h
  refine ⟨by rw [he 102 (by decide)]; exact qc.congr e, ?_, ?_, ?_, by rw [e44]; exact cle⟩
  · rw [he 103 (by decide)]; unfold hd; rw [e43, e44]; exact h103
  · rw [he 104 (by decide)]; unfold hd; rw [e43, e44]; exact h104
  · rw [e43, e17]; exact cp

section
variable [Host] {k S Sm n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- The slot's address. -/
theorem Sl.a_toNat (hI : Inp S identity values r base n m0) {g : Nat → BitVec 64} {k0 : Nat}
    (h : Sl n m0 g k0) : (g 43).toNat = (reg m0 .rdx).toNat + 96 * k0 ∧
      (g 43).toNat + 24 * (g 44).toNat ≤ (reg m0 .rdx).toNat + outN n := by
  have ho := hI.outOff.1
  unfold NoWrap at ho
  have := h.lt; have := h.sz
  have e : (g 43).toNat = (reg m0 .rdx).toNat + 96 * k0 := by
    rw [h.a, toNat_add_ofNat _ _ (by unfold outN at ho; omega)]
  refine ⟨e, ?_⟩
  rw [e]; unfold outN; omega

/-- **QC's memory**: the rows done before the slot and the stage. -/
theorem QC.mem (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {k0 fl : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : QC n identity values r base m0 k0 fl g d) (hf : Fixed m0 440 g)
    (hk : ∀ a, ((reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (g 43).toNat) ∨
      ((g 17).toNat + 96 ≤ a.toNat ∧ a.toNat < (g 17).toNat + 288) → d'.dmem.get? a = d.dmem.get? a) :
    QC n identity values r base m0 k0 fl g d' := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, -⟩ := h.sl.a_toNat hI
  have ho := hI.outOff.1
  unfold NoWrap at ho
  have := h.sl.lt
  have hs4 := h.sl.four
  refine ⟨h.b1, h.sl, esAt_keep h.done fun i hi => hk _ (.inl ?_), esAt_keep h.staged fun i hi => hk _ (.inr ?_), h.it⟩
  · rw [rowsL_length] at hi
    rw [toNat_add_ofNat _ _ (by unfold outN at ho; omega)]; omega
  · rw [rowsL_length] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

/-- The stage's bytes and the output's are apart from the bytes a call to the output changes. -/
theorem notCh (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {g : Nat → BitVec 64} (hf : Fixed m0 440 g)
    {dst : BitVec 64} {len : Nat}
    (hdl : len = 0 ∨ (reg m0 .rdx).toNat ≤ dst.toNat ∧ dst.toNat + len ≤ (reg m0 .rdx).toNat + outN n)
    {a : BitVec 64} (ha : ((reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdx).toNat + outN n ∧
      ¬(dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len)) ∨
      ((g 17).toNat + 96 ≤ a.toNat ∧ a.toNat < (g 17).toNat + 288)) : ¬Ch S m0 dst len a := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  have ho := out_apart hI
  have hn := hI.outOff.1
  unfold NoWrap at hn
  unfold outN at ho hn ha hdl
  rintro (h | h | h)
  · unfold FrameW at h; omega
  · rcases hdl with rfl | hdl
    · unfold InRange at h; omega
    · rw [inRange_iff (by omega)] at h; omega
  · omega

/-- **The head's `memcpy`**: the slot's first bytes to its next 64-byte boundary, to `c348`. -/
theorem c328_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    (hcpy : MemcpySpec Sm) (hSm : Sm + 448 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c328 (fun g d => Bs S n m0 g d ∧ Q328 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH c348 (fun g d => Bs S n m0 g d ∧ Q348 n identity values r base m0 g d) g' st' ∧
      g' 33 = g 33) st := by
  obtain ⟨hB, k0, hq⟩ := hA.p
  have hf := hA.fixed
  have hsf := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := hq.sl.a_toNat hI
  have ho := out_apart hI
  have hn := hI.outOff.1
  unfold NoWrap at hn
  unfold outN at ho hn hle
  have hal := hI.align
  have hs4 := hq.sl.four
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC328 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := c328.envAt k g st.data
  have b0 : env.base 0 = g 17 := base_rs (rs := rs1) rfl (by decide)
  have hrsp : rspOf st1.data = g 17 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 (-8)) aC328.1]
    show env.base 0 + BitVec.ofInt 64 (-8) = _
    rw [b0, BitVec.sub_eq_add_neg]; rfl
  have hdi : reg st1.data .rdi = g 43 := hm.regs .rdi (.var 43) aC328.2.1
  have hsi : reg st1.data .rsi = g 17 + BitVec.ofNat 64 96 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 96) aC328.2.2.1]
    show env.base 0 + BitVec.ofInt 64 96 = _
    rw [b0]; rfl
  have e103 : (gOf σcC328 env 103).toNat = hd g := by
    rw [gOf_lookup (T := minS (.bin .add .W64 (.bin .shl .W64 (.var 44) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.var 44) (.lit 3)) (.lit 2)))
      (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 43) (.lit 56)) (.lit 18446744073709551552)) (.var 43))) rfl,
      minS_eval]
    show min (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 44) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 44) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat
      (BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 43) (BitVec.ofNat 64 56))
        (BitVec.ofNat 64 18446744073709551552)) (g 43)).toNat = _
    rw [slotB (by omega), gap_toNat (by omega) (by omega)]
    rfl
  have hdx : (reg st1.data .rdx).toNat = hd g := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ aC328.2.2.2]
    exact e103
  have hhd : hd g ≤ 24 * (g 44).toNat ∧ hd g ≤ 56 := by unfold hd; omega
  have hkp : ∀ i ∈ sG ++ itG ++ [102], gOf σcC328 env i = g i := gOf_keepAll rfl (by decide)
  refine (mstep (Q' := Q348 n identity values r base m0) hI hS hcpy hSm hA rfl rfl rfl rfl rfl rfl
    hq.b1.2.1 hq.b1.2.2 hm hpc rfl (.inl rfl) cC328 (by decide) hrsp (len := hd g) hdi hsi hdx (.inr (.inl ⟨by omega, by unfold outN; omega⟩))
    (fun a ha => .inr ?_)
    ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun d2 hcp hch => ?_).mono
    fun st2 h => ⟨_, h, hkp 33 (by simp [sG])⟩
  · rw [inRange_iff (by omega)] at ha
    rw [out_iff hI]; unfold outN; omega
  · have hnc : ∀ a, ((reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (g 43).toNat) ∨
        ((g 17).toNat + 96 ≤ a.toNat ∧ a.toNat < (g 17).toNat + 288) → d2.dmem.get? a = st.data.dmem.get? a :=
      fun a ha => hch a (notCh hI hS hf (.inr ⟨by omega, by unfold outN; omega⟩) (ha.imp (fun h => ⟨h.1, by unfold outN; omega, by omega⟩) id))
    have hst : ∀ i < 192, d2.dmem.get? (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) := fun i hi =>
      hnc _ (.inr (by rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega))
    have ehd : hd (gOf σcC328 env) = hd g := by unfold hd; rw [hkp 43 (by simp [sG]), hkp 44 (by simp [sG])]
    have eX : (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 44) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 44) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat =
        24 * (g 44).toNat := slotB (by omega)
    refine ⟨k0, ⟨by rw [hkp 102 (by simp)]; exact (hq.mem hI hS hf hnc).congr fun i hi => hkp i (List.mem_append_left _ hi),
      e103.trans ehd.symm, ?_, ?_, by rw [e103, hkp 44 (by simp [sG])]; exact hhd.1⟩⟩
    · show (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 44) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 44) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)))
        (gOf σcC328 env 103)).toNat = _
      rw [sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e103, eX]; exact hhd.1), e103, eX, ehd,
        hkp 44 (by simp [sG])]
    · rw [e103, hkp 43 (by simp [sG]), hkp 17 (by simp [sG])]
      intro i hi
      rw [hcp i (by omega), lowW_keep hI hS rfl hf hA.p.1.ret hm hA.wf lC328 (by
        rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega), hst i (by omega)]

end

end

end ProverAsm.Bus.X64.FoldWindow
