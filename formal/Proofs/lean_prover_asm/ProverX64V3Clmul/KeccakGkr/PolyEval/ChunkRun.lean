module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.ChunkSym
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.ChunkSym
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.Cfg.Frame

/-!
# One chunk of `PolyEval::new` on the machine

**`chunk_spec`**: from `b13` (just after `memset` zeroed the table at RSP + 392), with the chunk's
eight weights `w` at R15 + R14, the machine reaches `b17` (the `memmove` of the table out) with entry
`b < 256` of the table the `F192` `entry w b`: limb `j` the xor of the weights' limbs `j` that `b`'s
bits pick, which is `byte_sums`' entry in `E` (`toE_entry`). Memory changed only in the frame's
scratch (`Scr`), RSP kept, R14 the word at RSP + 152.

The run: `b13` (`step13`) gives entries 0 to 63; the loops `b14` and `b16` (`loop_spec`, by
`iter_spec`, each iteration four entries `2^k + 4 i ..` from `4 i ..` and weight `k`) give 64 to 127
and 128 to 255; `b15` between them broadcasts weight 7. The invariant is `Tab n`: the first `n`
entries written, memory as at `b13` outside the scratch.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.PolyEvalNew ProverAsm.FieldE
open ProverX64V3Clmul.Runtime

@[expose] public section

/-- Limb `j` of an `F192`. -/
def limb (e : F192) : Nat → BitVec 64
  | 0 => e.c0
  | 1 => e.c1
  | _ => e.c2

/-- The weights' address at `b13`: R15 + R14. -/
def wBase (m : MachineData) : BitVec 64 := reg m .r15 + reg m .r14

/-- The frame's scratch that the chunk writes: RSP + 32 to RSP + 344 but the 16 bytes at RSP + 144
(the caller's `out` and the chunk count), and the table but entry 0. -/
def Scr (sp a : BitVec 64) : Prop :=
  InRange (sp + 32#64) 112 a ∨ InRange (sp + 160#64) 184 a ∨ InRange (sp + 416#64) 6120 a

/-- The address of limb `j` of entry `b` of the table at RSP + 392. -/
def cellAt (sp : BitVec 64) (b j : Nat) : BitVec 64 := sp + BitVec.ofNat 64 (392 + 24 * b + 8 * j)

/-- **A chunk's precondition** at `b13`: the frame of `frameSize` bytes from RSP and the weights'
192 bytes data memory apart, not wrapping; the powers' pointer R15 at RSP + 8, the weights' address
at RSP + 344, `nC` at RSP + 152; entry 0 zero; the weights. -/
structure ChunkPre (w : Nat → F192) (nC : BitVec 64) (m : MachineData) : Prop where
  noWrap : (rspOf m).toNat + frameSize ≤ 2 ^ 64
  mapped : Mapped m.dmem (rspOf m) frameSize
  wNoWrap : (wBase m).toNat + 192 ≤ 2 ^ 64
  wMapped : Mapped m.dmem (wBase m) 192
  apart : (rspOf m).toNat + frameSize ≤ (wBase m).toNat ∨ (wBase m).toNat + 192 ≤ (rspOf m).toNat
  p8 : KeccakF.WordAt m.dmem (rspOf m + BitVec.ofNat 64 8) (reg m .r15)
  w344 : KeccakF.WordAt m.dmem (rspOf m + BitVec.ofNat 64 344) (wBase m)
  n152 : KeccakF.WordAt m.dmem (rspOf m + BitVec.ofNat 64 152) nC
  zero : ∀ j < 3, KeccakF.WordAt m.dmem (cellAt (rspOf m) 0 j) 0
  wts : ∀ i < 8, ∀ j < 3,
    KeccakF.WordAt m.dmem (wBase m + BitVec.ofNat 64 (24 * i + 8 * j)) (limb (w i) j)

/-- **The table's first `n` entries written**, memory as at `b13` (`m`) outside the scratch. -/
structure Tab (w : Nat → F192) (m d : MachineData) (n : Nat) : Prop where
  rsp : rspOf d = rspOf m
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Scr (rspOf m))
  cells : ∀ b < n, ∀ j < 3, KeccakF.WordAt d.dmem (cellAt (rspOf m) b j) (limb (entry w b) j)
  df : d.df = m.df

/-- The `ymm` register of a limb: `ymm0` to `ymm2`. -/
def mmOf : Nat → RegMm
  | 0 => .mm0
  | 1 => .mm1
  | _ => .mm2

/-- A vector register holding `c` in its four low lanes, zero above. -/
def Bcast (z : BitVec 512) (c : BitVec 64) : Prop := ∀ l, 64 * l < 512 → lane64 z l = if l < 4 then c else 0

end

public section

theorem limb_entry (w : Nat → F192) (b : Nat) :
    ∀ j < 3, limb (entry w b) j = bsum (fun i ↦ limb (w i) j) b
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem vlaneAt_bcast (v : Sym) (l : Nat) : vlaneAt (bcast v) l = if l < 4 then v else .lit 0 := by
  match l with
  | 0 | 1 | 2 | 3 => rfl
  | l + 4 => simp [vlaneAt, bcast]

theorem VecOk.bcast [Kraken.Labels] {env : Env} {v : Sym} {z : BitVec 512}
    (h : VecOk env (bcast v) z) : Bcast z (v.eval env) := fun l hl ↦ by
  rw [h l hl, vlaneAt_bcast]
  split <;> simp [Sym.eval]

theorem Bcast.vecOk [Kraken.Labels] {env : Env} {v : Sym} {z : BitVec 512}
    (h : Bcast z (v.eval env)) : VecOk env (bcast v) z := fun l hl ↦ by
  rw [h l hl, vlaneAt_bcast]
  split <;> simp [Sym.eval]

/-! ## Cells written by a block -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {d : MachineData}

/-- **A cell of the writes**: the 8 bytes there in memory, a value whose halves are the leaves'. -/
theorem cell_of (hm : Match env S d) {r : Nat} {base : BitVec 64} {sz o : Nat}
    (hb : env.regions[r]? = some (base, sz)) (hle : o + 8 ≤ sz) {e0 e1 : List (Sym × Bool)}
    (hc : cellIs S.mem r o e0 e1 = true) :
    ∃ v, KeccakF.WordAt d.dmem (base + BitVec.ofNat 64 o) v ∧ half v false = xorH env e0 ∧
      half v true = xorH env e1 := by
  obtain ⟨s, hf, hp⟩ := cellOk_spec hc
  simp only [Bool.and_eq_true] at hp
  exact ⟨s.eval env, hm.bytesAt_write hb hle hf, halvesIs_eval env hp.1, halvesIs_eval env hp.2⟩

omit [Kraken.Labels] in
/-- The writes of `S`, all in region `r` (at `base`) from `lo` to `hi`, cover only those bytes. -/
theorem written_in {P : Write → Bool} (hall : S.mem.all P = true) {r lo hi : Nat}
    (hP : ∀ w, P w = true → w.r = r ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) {base : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (base, sz)) {a : BitVec 64} (ha : Written env S a) :
    base.toNat + lo ≤ a.toNat ∧ a.toNat < base.toNat + hi := by
  obtain ⟨w, hw, b, s, hbs, h1, h2⟩ := ha
  obtain ⟨hr, hlo, hhi⟩ := hP w (List.all_eq_true.mp hall w hw)
  rw [hr, hb] at hbs
  cases hbs
  omega

end

/-- A word's bytes, one by one. -/
theorem wordAt_byte {d : DataMem} {a v : BitVec 64} {o : Nat}
    (h : KeccakF.WordAt d (a + BitVec.ofNat 64 o) v) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf v i) := by
  have := h i (by simp [hi])
  rw [add_ofNat_add] at this
  simpa using this

theorem inRange_of_toNat {a q : BitVec 64} {n : Nat} (hw : a.toNat + n ≤ 2 ^ 64)
    (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) : InRange a n q :=
  (Runtime.inRange_iff hw).mpr ⟨h1, h2⟩

theorem toNat_add_ofNat {a : BitVec 64} {x : Nat} (h : a.toNat + x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x).toNat = a.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]

end

/-! ## `b13` -/

public section

variable [Host] {k : Nat} {w : Nat → F192} {nC : BitVec 64} {m : MachineData}

/-- `b13`'s environment: the frame and the weights. -/
abbrev env13 (m d : MachineData) : Env := Env.ofMachine d [(rspOf m, frameSize), (wBase m, 192)]

omit [Host] in
theorem ChunkPre.wf13 (P : ChunkPre w nC m) : (env13 m m).WF where
  noWrap r b n h := by
    match r, h with
    | 0, h => cases h; exact P.noWrap
    | 1, h => cases h; exact P.wNoWrap
  mapped r b n h := by
    match r, h with
    | 0, h => cases h; exact P.mapped
    | 1, h => cases h; exact P.wMapped
  disjoint r r' b b' n n' hne h h' := by
    match r, r', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, h, h' => cases h; cases h'; exact P.apart
    | 1, 0, h, h' => cases h; cases h'; exact P.apart.symm
    | 1, 1, _, _ => exact absurd rfl hne

theorem ChunkPre.match13 (P : ChunkPre w nC m) : Match (env13 m m) s13 m := by
  have hb := match_ofMachine (m := m) (regions := [(rspOf m, frameSize), (wBase m, 192)])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [frameSize, 192]) (known := [(.rsp, .ptr 0 0)])
    (labels := []) (bounds := []) (aliases := [(wAddr, 1, 0)]) ⟨rfl, rfl, trivial⟩
    ⟨by simp [Sym.eval, rspOf], trivial⟩ trivial trivial ⟨by simp [Sym.eval, wAddr, wBase,
      BinOp.apply], trivial⟩
  refine { hb with known := ?_ }
  intro wr hw i hi
  simp only [s13, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact wordAt_byte P.p8 hi
  · exact wordAt_byte (o := 392) (P.zero 0 (by omega)) hi
  · exact wordAt_byte (o := 400) (P.zero 1 (by omega)) hi
  · exact wordAt_byte (o := 408) (P.zero 2 (by omega)) hi

omit [Host] in
theorem bsum_congr {x y : Nat → BitVec 64} (h : ∀ i < 8, x i = y i) (b : Nat) : bsum x b = bsum y b := by
  unfold bsum sel
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldr_cons, List.foldr_nil, h 0 (by omega), h 1 (by omega), h 2 (by omega),
    h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

omit [Host] in
theorem bsum_zero (x : Nat → BitVec 64) : bsum x 0 = 0 := by
  simp [bsum, sel, List.range_succ]

theorem ChunkPre.load13 (P : ChunkPre w nC m) {d : MachineData} (hd : d.dmem = m.dmem) :
    ∀ i < 8, ∀ j < 3, (wLeaf j i).eval (env13 m d) = limb (w i) j := fun i hi j hj ↦
  KeccakF.load_of_wordAt (env := env13 m d) (by
    show KeccakF.WordAt d.dmem _ _
    rw [hd]
    exact P.wts i hi j hj)

omit [Host] in
/-- `b13`'s writes are in the scratch. -/
theorem ChunkPre.scr13 (P : ChunkPre w nC m) {a : BitVec 64} (ha : Written (env13 m m) q13.out a) :
    Scr (rspOf m) a := by
  have hw := P.noWrap
  unfold frameSize at hw
  obtain ⟨wr, hwr, b, sz, hbs, h1, h2⟩ := ha
  have hin := List.all_eq_true.mp q13_writes wr hwr
  simp only [in13, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hr, hin⟩ := hin
  rw [hr] at hbs
  cases hbs
  rcases hin with (hin | hin) | hin
  · exact .inl (inRange_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
  · exact .inr (.inl (inRange_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)))
  · exact .inr (.inr (inRange_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)))

omit [Host] in
/-- A cell of the table is not in `b13`'s first scratch range, and is in the second unless it is
entry 0's. -/
theorem cell_scr {sp : BitVec 64} (hw : sp.toNat + frameSize ≤ 2 ^ 64) {b j : Nat} (hb : b < 256)
    (hj : j < 3) {i : Nat} (hi : i < 8) :
    (cellAt sp b j + BitVec.ofNat 64 i).toNat = sp.toNat + (392 + 24 * b + 8 * j + i) := by
  unfold frameSize at hw
  rw [cellAt, add_ofNat_add, toNat_add_ofNat (by omega)]

omit [Host] in
theorem not_scr_cell0 {sp : BitVec 64} (hw : sp.toNat + frameSize ≤ 2 ^ 64) {j : Nat} (hj : j < 3)
    {i : Nat} (hi : i < 8) : ¬ Scr sp (cellAt sp 0 j + BitVec.ofNat 64 i) := by
  have hc := cell_scr hw (b := 0) (by omega) hj hi
  unfold frameSize at hw
  unfold Scr
  rw [Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega), hc,
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
  omega

/-- **`b13`**: entries 0 to 63, weight 6's limbs broadcast in `ymm0` to `ymm2`, RAX zero; then
`b14`. -/
theorem step13 (hp : Placed code k) (P : ChunkPre w nC m) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + b14Offset) → Tab w m st.data 64 →
      reg st.data .rax = 0 → (∀ j < 3, Bcast (st.data.zmms.get512 (mmOf j)) (limb (w 6) j)) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  have hk : b13.IsInfixAt Host.prog (k + b13Offset) := b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := P.wf13
  refine exec_then hk q13.run hwf (fun l h ↦ by rw [q13_exit] at h; cases h) P.match13
    fun st hm hpc ↦ ?_
  rw [q13_exit] at hpc
  simp only [PcOk, Nat.add_assoc, b13_next] at hpc
  obtain ⟨hrsp, hrax, hm0, hm1, hm2⟩ := q13_regs
  have hld := P.load13 rfl
  have hsame : SameOutside m.dmem st.data.dmem (Scr (rspOf m)) :=
    (hm.sameOutside hwf).mono fun a ha ↦ P.scr13 ha
  have hnw := P.noWrap
  refine cont st hpc ⟨?_, hm.kept hwf, hsame, ?_, hm.df⟩ ?_ ?_
  · have := hm.regs .rsp _ hrsp
    simpa [Sym.eval, rspOf] using this
  · intro b hb j hj
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · rw [limb_entry w 0 j hj, bsum_zero]
      exact BytesAt.of_same (P.zero j hj) fun i hi ↦ hsame _ (not_scr_cell0 hnw hj (by simpa using hi))
    · have hc := List.all_eq_true.mp (List.all_eq_true.mp q13_cells b
        (List.mem_range'_1.mpr ⟨hb1, by omega⟩)) j (List.mem_range.mpr hj)
      obtain ⟨v, hv, h0, h1⟩ := cell_of hm (r := 0) rfl (by unfold frameSize; omega) hc
      have hvb : v = limb (entry w b) j := by
        rw [limb_entry w b j hj]
        have e : bsum (fun i ↦ (wLeaf j i).eval (env13 m m)) b = bsum (fun i ↦ limb (w i) j) b :=
          bsum_congr (fun i hi ↦ hld i hi j hj) b
        apply eq_of_half
        · rw [h0, xorH_leaves, e]
        · rw [h1, xorH_leaves, e]
      rw [← hvb]
      exact hv
  · have := hm.regs .rax _ hrax
    simpa [Sym.eval] using this
  · intro j hj
    match j, hj with
    | 0, _ => have := VecOk.bcast (hm.vregs .mm0 _ hm0); rwa [hld 6 (by omega) 0 (by omega)] at this
    | 1, _ => have := VecOk.bcast (hm.vregs .mm1 _ hm1); rwa [hld 6 (by omega) 1 (by omega)] at this
    | 2, _ => have := VecOk.bcast (hm.vregs .mm2 _ hm2); rwa [hld 6 (by omega) 2 (by omega)] at this

/-! ## The loops -/

/-- **In loop `kb`** (6 or 7) at iteration `i`: entries below `2^kb + 4 i` written, RAX `96 i`,
weight `kb`'s limbs broadcast. -/
structure Lp (w : Nat → F192) (m : MachineData) (kb i : Nat) (d : MachineData) : Prop
    extends Tab w m d (2 ^ kb + 4 * i) where
  rax : reg d .rax = BitVec.ofNat 64 (96 * i)
  bc : ∀ j < 3, Bcast (d.zmms.get512 (mmOf j)) (limb (w kb) j)

/-- An iteration's environment: the window from RSP + 392 + 96 `i`, the broadcast limbs. -/
abbrev envL (w : Nat → F192) (m d : MachineData) (kb i : Nat) : Env :=
  Env.ofMachine d [(rspOf m + BitVec.ofNat 64 (392 + 96 * i), 24 * 2 ^ kb + 96)] (limb (w kb))

omit [Host] in
theorem iter_wf (P : ChunkPre w nC m) {kb i : Nat} (hkb : kb ≤ 7) (hi : 4 * (i + 1) ≤ 2 ^ kb)
    {d : MachineData} (T : Tab w m d (2 ^ kb + 4 * i)) : (envL w m d kb i).WF := by
  have hnw := P.noWrap
  unfold frameSize at hnw
  have h2 : 2 ^ kb ≤ 128 := le_trans (Nat.pow_le_pow_right (by norm_num) hkb) (by norm_num)
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hne h h' ↦ ?_⟩
  · match r, h with
    | 0, h =>
      cases h
      rw [toNat_add_ofNat (by omega)]
      omega
  · match r, h with
    | 0, h =>
      cases h
      intro t ht
      rw [add_ofNat_add]
      exact T.kept _ (P.mapped _ (by unfold frameSize; omega))
  · match r, r', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne

theorem iter_match {kb i : Nat} {d : MachineData} (L : Lp w m kb i d) : Match (envL w m d kb i) (sLoop (24 * 2 ^ kb + 96)) d := by
  have hb := match_ofMachine (m := d)
    (regions := [(rspOf m + BitVec.ofNat 64 (392 + 96 * i), 24 * 2 ^ kb + 96)]) (vars := limb (w kb))
    (ret := 0) (sregions := [24 * 2 ^ kb + 96]) (known := []) (labels := []) (bounds := [])
    (aliases := [(.bin .add .W64 (.reg .rsp) (.reg .rax), 0, -392)]) ⟨rfl, trivial⟩ trivial
    trivial trivial ⟨?_, trivial⟩
  · refine { hb with vregs := ?_ }
    intro r ls h
    simp only [sLoop, SState.vreg, vlookup] at h
    split at h
    · rename_i hr
      cases h
      subst hr
      exact Bcast.vecOk (L.bc 0 (by omega))
    · split at h
      · rename_i hr
        cases h
        subst hr
        exact Bcast.vecOk (L.bc 1 (by omega))
      · split at h
        · rename_i hr
          cases h
          subst hr
          exact Bcast.vecOk (L.bc 2 (by omega))
        · cases h
  · show BinOp.apply .add .W64 (d.regs.get64 .rsp) (d.regs.get64 .rax) =
      rspOf m + BitVec.ofNat 64 (392 + 96 * i) + BitVec.ofInt 64 (-392)
    have e1 : d.regs.get64 .rsp = rspOf m := L.rsp
    have e2 : d.regs.get64 .rax = BitVec.ofNat 64 (96 * i) := L.rax
    simp only [BinOp.apply, low_W64, ext_W64, e1, e2, BitVec.ofNat_add,
      show BitVec.ofInt 64 (-392) = 0#64 - 392#64 by decide]
    abel

omit [Host] in
theorem window_cell {sp : BitVec 64} {i o b j : Nat} (h : 392 + 96 * i + o = 392 + 24 * b + 8 * j) :
    sp + BitVec.ofNat 64 (392 + 96 * i) + BitVec.ofNat 64 o = cellAt sp b j := by
  rw [add_ofNat_add, cellAt, h]

/-- **One iteration of loop `kb`**: entries `2^kb + 4 i` to `2^kb + 4 i + 3`, RAX `96 (i + 1)`, R14
kept; then the loop's head `lab`, or past the block after the last iteration. -/
theorem iter {bl : List Directive} {kl : Nat} {Sq : SState} {lab : Label} {kb i : Nat}
    (hkb : kb ≤ 7) (hk : bl.IsInfixAt Host.prog kl)
    (hx : exec bl (sLoop (24 * 2 ^ kb + 96)) = some (Sq, .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 96) (.reg .rax)) (.lit (24 * 2 ^ kb)))) lab))
    (hregs : Sq.reg .rax = some (.bin .add .W64 (.lit 96) (.reg .rax)) ∧
      Sq.reg .rsp = some (.reg .rsp) ∧ Sq.reg .r14 = some (.reg .r14) ∧
      Sq.vreg .mm0 = some (bcast (.var 0)) ∧ Sq.vreg .mm1 = some (bcast (.var 1)) ∧
      Sq.vreg .mm2 = some (bcast (.var 2)))
    (hwr : Sq.mem.all (inDst (24 * 2 ^ kb)) = true)
    (hcells : (List.range 12).all (fun q ↦ cellIs Sq.mem 0 (24 * 2 ^ kb + 8 * q) (loopLeaves q false)
      (loopLeaves q true)) = true)
    (P : ChunkPre w nC m) {st : MachineState} (L : Lp w m kb i st.data) (hi : 4 * (i + 1) ≤ 2 ^ kb)
    (hpc : st.pc = Host.addrOf kl) {R : MachineState → Prop}
    (cont : ∀ st', Lp w m kb (i + 1) st'.data → reg st'.data .r14 = reg st.data .r14 →
      st'.pc = (if 4 * (i + 1) = 2 ^ kb then Host.addrOf (kl + bl.length)
        else Kraken.Labels.label! lab) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := iter_wf P hkb hi L.toTab
  have hm := iter_match L
  have hnw := P.noWrap
  unfold frameSize at hnw
  have h2 : 2 ^ kb ≤ 128 := le_trans (Nat.pow_le_pow_right (by norm_num) hkb) (by norm_num)
  have hkb8 : kb < 8 := by omega
  obtain ⟨hrax, hrsp, hr14, hv0, hv1, hv2⟩ := hregs
  refine exec_at hk hx hwf (fun l h ↦ by cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
  have e2 : st.data.regs.get64 .rax = BitVec.ofNat 64 (96 * i) := L.rax
  have erax : reg st1.data .rax = BitVec.ofNat 64 (96 * (i + 1)) := by
    have := hm1.regs .rax _ hrax
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, e2] at this
    show st1.data.regs.get64 .rax = _
    rw [this, ← BitVec.ofNat_add]
    congr 1
    ring
  have ersp : reg st1.data .rsp = reg st.data .rsp := by
    have := hm1.regs .rsp _ hrsp
    simpa [Sym.eval] using this
  have er14 : reg st1.data .r14 = reg st.data .r14 := by
    have := hm1.regs .r14 _ hr14
    simpa [Sym.eval] using this
  have hsum : BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BitVec.ofNat 64 (96 * i)) =
      BitVec.ofNat 64 (96 * (i + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    congr 1
    ring
  have hkey : (BitVec.ofNat 64 (96 * (i + 1)) == BitVec.ofNat 64 (24 * 2 ^ kb)) =
      decide (4 * (i + 1) = 2 ^ kb) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hcond : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.reg .rax))
      (.lit (24 * 2 ^ kb)))).eval (envL w m st.data kb i) = !decide (4 * (i + 1) = 2 ^ kb) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs, e2, hsum, low_W64]
    rw [hkey]
  simp only [PcOk, hcond] at hpc1
  have hbase : (rspOf m + BitVec.ofNat 64 (392 + 96 * i)).toNat = (rspOf m).toNat + (392 + 96 * i) :=
    toNat_add_ofNat (by omega)
  -- The writes: the destination's 96 bytes.
  have hwin : ∀ a, Written (envL w m st.data kb i) Sq a →
      (rspOf m).toNat + (392 + 96 * i) + 24 * 2 ^ kb ≤ a.toNat ∧
        a.toNat < (rspOf m).toNat + (392 + 96 * i) + (24 * 2 ^ kb + 96) := by
    intro a ha
    have := written_in hwr (r := 0) (lo := 24 * 2 ^ kb) (hi := 24 * 2 ^ kb + 96) (fun wr h ↦ by
      simp only [inDst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1, h.2.1, h.2.2⟩) rfl ha
    rw [hbase] at this
    exact this
  have hsame1 := hm1.sameOutside hwf
  refine cont st1 ⟨⟨?_, L.kept.trans (hm1.kept hwf), ?_, ?_, hm1.df.trans L.df⟩, erax, ?_⟩ er14 ?_
  · exact ersp.trans L.rsp
  · refine (L.same.trans hsame1).mono fun a h ↦ h.elim id fun ha ↦ .inr (.inr ?_)
    have := hwin a ha
    exact inRange_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  · intro b hb j hj
    by_cases hold : b < 2 ^ kb + 4 * i
    · refine BytesAt.of_same (L.cells b hold j hj) fun t ht ↦ ?_
      simp only [List.length_map, List.length_range] at ht
      refine (hsame1 _ fun ha ↦ ?_)
      have := hwin _ ha
      rw [cell_scr hnw (by omega) hj ht] at this
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, b = 2 ^ kb + 4 * i + t := ⟨b - (2 ^ kb + 4 * i), by omega⟩
      have ht : t < 4 := by omega
      have hq : 3 * t + j < 12 := by omega
      have hc := List.all_eq_true.mp hcells (3 * t + j) (List.mem_range.mpr hq)
      obtain ⟨v, hv, h0, h1⟩ := cell_of hm1 (r := 0) rfl (by omega) hc
      rw [window_cell (b := 2 ^ kb + 4 * i + t) (j := j) (by omega)] at hv
      have hsrc : (Sym.load 0 (8 * (3 * t + j)) 8).eval (envL w m st.data kb i) =
          limb (entry w (4 * i + t)) j := by
        refine KeccakF.load_of_wordAt (env := envL w m st.data kb i) ?_
        show KeccakF.WordAt st.data.dmem (rspOf m + BitVec.ofNat 64 (392 + 96 * i) +
          BitVec.ofNat 64 (8 * (3 * t + j))) _
        rw [window_cell (b := 4 * i + t) (j := j) (by omega)]
        exact L.cells _ (by omega) j hj
      have hvar : (Sym.var ((3 * t + j) % 3)).eval (envL w m st.data kb i) = limb (w kb) j := by
        show limb (w kb) ((3 * t + j) % 3) = _
        rw [show (3 * t + j) % 3 = j by omega]
      have hvb : v = limb (entry w (4 * i + t)) j ^^^ limb (w kb) j := by
        apply eq_of_half
        · rw [h0, half_xor, loopLeaves, xorH_cons, xorH_cons, xorH_nil, hsrc, hvar]
          simp
        · rw [h1, half_xor, loopLeaves, xorH_cons, xorH_cons, xorH_nil, hsrc, hvar]
          simp
      rw [limb_entry w _ j hj, Nat.add_assoc, bsum_two_pow_add _ hkb8 (by omega),
        ← limb_entry w _ j hj, ← hvb, ← Nat.add_assoc]
      exact hv
  · intro j hj
    match j, hj with
    | 0, _ => exact VecOk.bcast (hm1.vregs .mm0 _ hv0)
    | 1, _ => exact VecOk.bcast (hm1.vregs .mm1 _ hv1)
    | 2, _ => exact VecOk.bcast (hm1.vregs .mm2 _ hv2)
  · rw [hpc1]
    by_cases h : 4 * (i + 1) = 2 ^ kb <;> simp [h]

/-- **Loop `kb`** from iteration `i`, `n` iterations left: all of them, then past the block with
entries below `2^(kb + 1)` written, R14 kept. -/
theorem loop_run {bl : List Directive} {kl : Nat} {Sq : SState} {lab : Label} {kb : Nat}
    (hkb : kb ≤ 7) (hk : bl.IsInfixAt Host.prog kl)
    (hx : exec bl (sLoop (24 * 2 ^ kb + 96)) = some (Sq, .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 96) (.reg .rax)) (.lit (24 * 2 ^ kb)))) lab))
    (hregs : Sq.reg .rax = some (.bin .add .W64 (.lit 96) (.reg .rax)) ∧
      Sq.reg .rsp = some (.reg .rsp) ∧ Sq.reg .r14 = some (.reg .r14) ∧
      Sq.vreg .mm0 = some (bcast (.var 0)) ∧ Sq.vreg .mm1 = some (bcast (.var 1)) ∧
      Sq.vreg .mm2 = some (bcast (.var 2)))
    (hwr : Sq.mem.all (inDst (24 * 2 ^ kb)) = true)
    (hcells : (List.range 12).all (fun q ↦ cellIs Sq.mem 0 (24 * 2 ^ kb + 8 * q) (loopLeaves q false)
      (loopLeaves q true)) = true)
    (hlab : Kraken.Labels.label! lab = Host.addrOf kl) (h4 : 4 ∣ 2 ^ kb)
    (P : ChunkPre w nC m) {R : MachineState → Prop} {r14 : BitVec 64}
    (cont : ∀ st', Tab w m st'.data (2 ^ (kb + 1)) → reg st'.data .r14 = r14 →
      st'.pc = Host.addrOf (kl + bl.length) → Eventually (step1 Host.exe) R st') :
    ∀ n i (st : MachineState), i + n = 2 ^ kb / 4 → 0 < n → Lp w m kb i st.data →
      reg st.data .r14 = r14 → st.pc = Host.addrOf kl → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ n ih =>
    intro i st hin _ L hr hpc
    refine iter hkb hk hx hregs hwr hcells P L (by omega) hpc fun st' L' hr' hpc' ↦ ?_
    by_cases hend : 4 * (i + 1) = 2 ^ kb
    · simp only [hend, ↓reduceIte] at hpc'
      refine cont st' ?_ (hr'.trans hr) hpc'
      have := L'.toTab
      rwa [hend, ← two_mul, ← pow_succ'] at this
    · simp only [hend, ↓reduceIte, hlab] at hpc'
      exact ih (i + 1) st' (by omega) (by omega) L' (hr'.trans hr) hpc'

/-! ## The whole chunk -/

omit [Host] in
/-- A frame word off the scratch: below RSP + 32, `out`'s or the chunk count's, or from RSP + 344
to the table. -/
theorem not_scr_frame {sp : BitVec 64} (hw : sp.toNat + frameSize ≤ 2 ^ 64) {o : Nat}
    (ho : o + 8 ≤ 32 ∨ (144 ≤ o ∧ o + 8 ≤ 160) ∨ (344 ≤ o ∧ o + 8 ≤ 416)) :
    ∀ i < 8, ¬ Scr sp (sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  unfold frameSize at hw
  unfold Scr
  rw [add_ofNat_add, Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega)]
  omega

omit [Host] in
/-- The weights are off the scratch. -/
theorem ChunkPre.not_scr_w (P : ChunkPre w nC m) {o : Nat} (ho : o + 8 ≤ 192) :
    ∀ i < 8, ¬ Scr (rspOf m) (wBase m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  have hw := P.noWrap
  have hww := P.wNoWrap
  have ha := P.apart
  unfold frameSize at hw ha
  unfold Scr
  rw [add_ofNat_add, Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    Runtime.inRange_iff (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega)]
  omega

omit [Host] in
theorem Tab.word {d : MachineData} {n : Nat} (T : Tab w m d n) {a v : BitVec 64}
    (h : KeccakF.WordAt m.dmem a v) (hs : ∀ i < 8, ¬ Scr (rspOf m) (a + BitVec.ofNat 64 i)) :
    KeccakF.WordAt d.dmem a v :=
  BytesAt.of_same h fun i hi ↦ T.same _ (hs i (by simpa using hi))

omit [Host] in
theorem ChunkPre.wf (P : ChunkPre w nC m) {d : MachineData} (hk : Kept m.dmem d.dmem) :
    (env13 m d).WF where
  noWrap := P.wf13.noWrap
  mapped r b n h i hi := hk _ (P.wf13.mapped r b n h i hi)
  disjoint := P.wf13.disjoint

/-- **`b15`**: weight 7's limbs broadcast, RAX zero, R14 the chunk count; then `b16`. -/
theorem step15 (hp : Placed code k) (P : ChunkPre w nC m) {st : MachineState}
    (T : Tab w m st.data 128) (hpc : st.pc = Host.addrOf (k + b15Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Lp w m 7 0 st'.data → reg st'.data .r14 = nC →
      st'.pc = Host.addrOf (k + b16Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk : b15.IsInfixAt Host.prog (k + b15Offset) := b15_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := P.wf T.kept
  have hnw := P.noWrap
  have hm : Match (env13 m st.data) s15 st.data := by
    have hb := match_ofMachine (m := st.data) (regions := [(rspOf m, frameSize), (wBase m, 192)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [frameSize, 192]) (known := [(.rsp, .ptr 0 0)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by simpa [Sym.eval, rspOf] using T.rsp, trivial⟩ trivial trivial trivial
    refine { hb with known := ?_ }
    intro wr hw i hi
    simp only [s15, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    have := T.word P.w344 (not_scr_frame (o := 344) hnw (by omega))
    simpa [Sym.eval] using wordAt_byte this hi
  refine exec_at hk q15.run hwf (fun l h ↦ by rw [q15_exit] at h; cases h) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  rw [q15_exit] at hpc1
  simp only [PcOk, Nat.add_assoc, b15_next] at hpc1
  obtain ⟨hrsp, hrax, hr14, hm0, hmm1, hmm2⟩ := q15_regs
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf q15_mem
  have hld : ∀ i < 8, ∀ j < 3, (wLeaf j i).eval (env13 m st.data) = limb (w i) j :=
    fun i hi j hj ↦ KeccakF.load_of_wordAt (env := env13 m st.data)
      (T.word (P.wts i hi j hj) (P.not_scr_w (o := 24 * i + 8 * j) (by omega)))
  have T1 : Tab w m st1.data 128 := { T with
    rsp := by have := hm1.regs .rsp _ hrsp; simpa [Sym.eval, rspOf] using this
    kept := by rw [hd]; exact T.kept
    same := by rw [hd]; exact T.same
    cells := by rw [hd]; exact T.cells
    df := hm1.df.trans T.df }
  refine cont st1 ⟨by simpa using T1, ?_, ?_⟩ ?_ hpc1
  · have := hm1.regs .rax _ hrax
    simpa [Sym.eval] using this
  · intro j hj
    match j, hj with
    | 0, _ => have := VecOk.bcast (hm1.vregs .mm0 _ hm0); rwa [hld 7 (by omega) 0 (by omega)] at this
    | 1, _ => have := VecOk.bcast (hm1.vregs .mm1 _ hmm1); rwa [hld 7 (by omega) 1 (by omega)] at this
    | 2, _ => have := VecOk.bcast (hm1.vregs .mm2 _ hmm2); rwa [hld 7 (by omega) 2 (by omega)] at this
  · have := hm1.regs .r14 _ hr14
    simp only [Sym.eval] at this
    rw [show reg st1.data .r14 = st1.data.regs.get64 .r14 from rfl, this]
    exact KeccakF.load_of_wordAt (env := env13 m st.data)
      (by simpa using T.word P.n152 (not_scr_frame (o := 152) hnw (by omega)))

/-- **A chunk of `PolyEval::new`**: from `b13`, after `memset`, the machine reaches `b17` with the
table's 256 entries `byte_sums`' on the chunk's weights (`Tab`, `toE_entry`), R14 the chunk count. -/
theorem chunk_spec (hp : Placed code k) (P : ChunkPre w nC m) {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + b17Offset) → Tab w m st.data 256 →
      reg st.data .r14 = nC → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  have hk14 : b14.IsInfixAt Host.prog (k + b14Offset) := b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk16 : b16.IsInfixAt Host.prog (k + b16Offset) := b16_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hl10 : Kraken.Labels.label! label_10 = Host.addrOf (k + b14Offset) := by
    rw [hp.label label_10_at, b14_label]
  have hl12 : Kraken.Labels.label! label_12 = Host.addrOf (k + b16Offset) := by
    rw [hp.label label_12_at, b16_label]
  -- Loop 7, after `b15`.
  have run16 : ∀ st, Lp w m 7 0 st.data → reg st.data .r14 = nC →
      st.pc = Host.addrOf (k + b16Offset) → Eventually (step1 Host.exe) R st :=
    fun st L hr hpc ↦ loop_run (kb := 7) (Sq := q16.out) (by omega) hk16
      (by rw [show 24 * 2 ^ 7 + 96 = 3168 from rfl, q16.run, q16_exit]; rfl) q16_regs (by simpa using q16_writes) (by simpa using q16_cells) hl12
      (by decide) P (fun st' T hr' hpc' ↦ cont st'
        (by rw [Nat.add_assoc, b16_next] at hpc'; exact hpc') (by simpa using T) hr')
      32 0 st (by decide) (by decide) L hr hpc
  -- Loop 6, after `b13`; `b15` between.
  refine step13 hp P fun st hpc T hrax hbc ↦ ?_
  refine loop_run (kb := 6) (Sq := q14.out) (r14 := reg st.data .r14) (by omega) hk14
    (by rw [show 24 * 2 ^ 6 + 96 = 1632 from rfl, q14.run, q14_exit]; rfl) q14_regs (by simpa using q14_writes) (by simpa using q14_cells) hl10
    (by decide) P (fun st' T' _ hpc' ↦ step15 hp P (by simpa using T')
      (by rw [Nat.add_assoc, b14_next] at hpc'; exact hpc') run16)
    16 0 st (by decide) (by decide) ⟨by simpa using T, by simpa using hrax, hbc⟩ rfl hpc

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
