module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Run
public import ProverAsm.Runtime.X64.GotSlots

/-!
# `next_level`'s trampoline: a task's head and its call of `products_into` (x86-64)

- The level's slice (`esAt_slice`), its bytes the inputs' (`reads_in`: the level is read from them).
- `head_call` (`wH`, the `div`, `wA` or `wB`): from the task loop's head at task `t`, `products_into`'s
  entry on the slice `cur[2048 t, 2048 t + 4 n)` into the stage (`PiAt`), or a panic's stop entry
  (the slice's bounds, which the hypotheses rule out but the code checks).
- `pi_pre`: there, `ProductsIntoPre`; `pi_call`: its return (`PiRet`): the stage holding task `t`'s
  values, memory changed only in the claim's stack but `stop`'s and the saved registers' words.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.ChunksArith
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF apart_of_bytes word_J scratchRet_iff scratch_iff
  load_word load_ptr bytes16 bytes24 test_ne_zero stop_or_ret inRange_add_nw ev_bin ev_un ev_reg ev_lit
  ev_var ev_ite ev_cmp ev_not)
open ProverX64V3Clmul.Calib (stackBelow_toNat)

@[expose] public section

/-- The chunk's scalars `n` and its address `D`. -/
def nOf (y : ChunksView) (t : Nat) : Nat := (y.chunk t).2
def dOf (y : ChunksView) (t : Nat) : BitVec 64 := off y.dst (24 * (y.chunk t).1)

/-- The slice of the level task `t` multiplies. -/
def slice' (cur : List E) (y : ChunksView) (t : Nat) : List E :=
  (cur.toArray.extract (4 * (y.chunk t).1) (4 * ((y.chunk t).1 + (y.chunk t).2))).toList

/-- The quotient and the remainder of the length by `512`, the head's `div`. -/
def qv (y : ChunksView) (i : Nat) : BitVec 64 :=
  if i = 0 then BitVec.ofNat 64 (y.len / 512) else BitVec.ofNat 64 (y.len % 512)

/-- The claim's stack but `stop`'s word and the saved registers'. -/
def Low (m : MachineData) (S : Nat) (q : BitVec 64) : Prop :=
  (rspOf m).toNat - S ≤ q.toNat ∧
    (q.toNat < (fb m).toNat + 8 ∨ (fb m).toNat + 16 ≤ q.toNat ∧ q.toNat < (fb m).toNat + 12320)

/-- Memory in task `t`'s run, from the head's `d0`: changed only in `Low` and the chunk, mapped
memory kept. -/
def Mid (m : MachineData) (S : Nat) (y : ChunksView) (t : Nat) (d0 d : DataMem) : Prop :=
  SameOutside d0 d (fun q ↦ Low m S q ∨ InRange (dOf y t) (24 * nOf y t) q) ∧ Kept d0 d

/-- At `products_into`'s entry for task `t`, from the head's memory `d0`. -/
structure PiAt [Host] (k : Nat) (m : MachineData) (y : ChunksView) (cp : BitVec 64) (t : Nat)
    (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! productsIntoLabel
  ret : retOf st.data = Host.addrOf (k + 96)
  sp : rspOf st.data = fb m
  di : reg st.data .rdi = cp + BitVec.ofNat 64 (24 * (2048 * t))
  si : reg st.data .rsi = BitVec.ofNat 64 (4 * nOf y t)
  dx : reg st.data .rdx = fb m + BitVec.ofNat 64 32
  cx : reg st.data .rcx = BitVec.ofNat 64 (nOf y t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf y t)
  r13 : reg st.data .r13 = dOf y t
  r14 : reg st.data .r14 = BitVec.ofNat 64 t
  rbx : reg st.data .rbx = y.w0
  so : SameOutside d0 st.data.dmem (InRange (fb m) 8)
  kept : Kept d0 st.data.dmem
  df : st.data.df = false

/-- Back from `products_into` (directive `96`): the stage holding task `t`'s values. -/
structure PiRet [Host] (k S : Nat) (m : MachineData) (y : ChunksView) (cur : List E) (t : Nat)
    (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  sp : rspOf st.data = fb m + BitVec.ofNat 64 8
  ax : reg st.data .rax = fb m + BitVec.ofNat 64 32
  dx : (reg st.data .rdx).toNat = nOf y t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf y t)
  r13 : reg st.data .r13 = dOf y t
  r14 : reg st.data .r14 = BitVec.ofNat 64 t
  rbx : reg st.data .rbx = y.w0
  stage : EsAt st.data.dmem (fb m + BitVec.ofNat 64 32) (vals cur y t)
  mid : Mid m S y t d0 st.data.dmem
  df : st.data.df = false

end

public section

/-! ## The level's slice -/

theorem flatMap_drop {f : E → List UInt8} (hf : ∀ x, (f x).length = 24) :
    ∀ (l : List E) (i : Nat), (l.drop i).flatMap f = (l.flatMap f).drop (24 * i)
  | [], i => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    rw [List.drop_succ_cons, flatMap_drop hf l i, List.flatMap_cons, List.drop_append, hf,
      List.drop_eq_nil_of_le (as := f x) (by rw [hf]; omega), List.nil_append,
      show 24 * (i + 1) - 24 = 24 * i by omega]

theorem flatMap_take {f : E → List UInt8} (hf : ∀ x, (f x).length = 24) :
    ∀ (l : List E) (i : Nat), (l.take i).flatMap f = (l.flatMap f).take (24 * i)
  | [], i => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, flatMap_take hf l i,
      List.take_append, List.take_of_length_le (l := f x) (by rw [hf]; omega), hf,
      show 24 * (i + 1) - 24 = 24 * i by omega]

theorem toBytes_len (x : E) : (E.toBytes x).length = 24 := by
  have := ChunksView.length_flatMap_toBytes [x]
  simpa using this

/-- **A slice of a level**: `n > 0` scalars from the `lo`th. -/
theorem esAt_slice {d : DataMem} {cp : BitVec 64} {cur : List E} (h : EsAt d cp cur) {lo n : Nat}
    (hn : 0 < n) (hlo : lo + n ≤ cur.length) :
    EsAt d (cp + BitVec.ofNat 64 (24 * lo)) (cur.toArray.extract lo (lo + n)).toList := by
  have hsl : (cur.toArray.extract lo (lo + n)).toList = (cur.drop lo).take n := by
    simp [List.extract_eq_take_drop]
  have hnw := h.1
  unfold NoWrap at hnw
  have hlen : ((cur.drop lo).take n).length = n := by simp; omega
  rw [hsl]
  refine ⟨by unfold NoWrap; rw [hlen, toNat_add_ofNat _ _ (by omega)]; omega, fun i hi ↦ ?_⟩
  have hB := ChunksView.length_flatMap_toBytes cur
  have hi' := hi
  rw [ChunksView.length_flatMap_toBytes, hlen] at hi'
  have hl : 24 * lo + i < (cur.flatMap E.toBytes).length := by rw [hB]; omega
  have e : ((cur.drop lo).take n).flatMap E.toBytes =
      ((cur.flatMap E.toBytes).drop (24 * lo)).take (24 * n) := by
    rw [flatMap_take toBytes_len, flatMap_drop toBytes_len]
  have hg : (((cur.drop lo).take n).flatMap E.toBytes)[i] = (cur.flatMap E.toBytes)[24 * lo + i] := by
    simp only [e, List.getElem_take, List.getElem_drop]
  rw [hg, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.2 _ hl

/-- **The level's bytes are the inputs'**: the job's environment, read from the inputs, holds them. -/
theorem reads_in {inputs : BitVec 64 → Prop} {d : DataMem} {cp : BitVec 64} {cur : List E}
    (h : Reads inputs (fun d ↦ EsAt d cp cur) d) {i : Nat} (hi : i < 24 * cur.length) :
    inputs (cp + BitVec.ofNat 64 i) := by
  refine Classical.byContradiction fun hn ↦ ?_
  have he := h d fun _ _ ↦ rfl
  have hl : i < (cur.flatMap E.toBytes).length := by rw [ChunksView.length_flatMap_toBytes]; exact hi
  have hb := he.2 i hl
  let d' := putBytes d (cp + BitVec.ofNat 64 i) [(cur.flatMap E.toBytes)[i] + 1]
  have hget : ∀ p, d'.get? p = if (p - (cp + BitVec.ofNat 64 i)).toNat < 1 then
      some ([(cur.flatMap E.toBytes)[i] + 1].getD (p - (cp + BitVec.ofNat 64 i)).toNat 0) else d.get? p :=
    fun p ↦ ChunksView.get?_putBytes _ _ _ _ (by simp)
  have he' := h d' fun p hp ↦ by
    rw [hget, ite_eq_right fun h1 ↦ hn ?_]
    have hp' : p = cp + BitVec.ofNat 64 i := by bv_omega
    rwa [← hp']
  have hb' := he'.2 i hl
  rw [hget, BitVec.sub_self, ite_eq_left (by simp)] at hb'
  simp only [BitVec.toNat_zero, List.getD_cons_zero, Option.some.injEq] at hb'
  have := congrArg UInt8.toNat hb'
  rw [UInt8.toNat_add] at this
  simp at this
  omega

/-! ## The head -/

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- The head's numbers at task `t`. -/
theorem Hyp.nums (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    (ht : t < cl.stop) :
    0 < nOf y t ∧ nOf y t ≤ 512 ∧ 512 * t + nOf y t ≤ y.len ∧ (y.chunk t).1 = 512 * t ∧
      2048 * t + 4 * nOf y t ≤ cur.length ∧ t < (y.len + 511) / 512 := by
  have htk : t < y.tasks := Nat.lt_of_lt_of_le ht hx.le
  have hw := hx.w512
  have hpos : 0 < y.width := hx.inv.2.2.2.1
  have hwt := ChunksView.chunk_fst_lt hpos htk
  have := hx.len4
  unfold nOf ChunksView.chunk
  unfold ChunksView.tasks at htk
  rw [hw] at hwt htk ⊢
  refine ⟨by omega, by omega, by omega, rfl, by omega, htk⟩

end

variable [Host] {k : Nat}

section
variable {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

omit [Host] in
theorem shl11_apply (t : Nat) (cp : BitVec 64) :
    BinOp.apply .add .W64 cp (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 11))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 11))
        (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = cp + BitVec.ofNat 64 (24 * (2048 * t)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 11) = 11 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits]
  omega

/-- **The head**: from the task loop's head at task `t`, `products_into`'s entry on task `t`'s
slice, or a panic's stop entry. -/
theorem head_call (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} {st : MachineState}
    (hl : LoopAt k S y (vals cur y) cl m t st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ PiAt k m y cp t st.data.dmem st') st := by
  obtain ⟨hn0, hn512, hnl, hc1, hcur, htk⟩ := hx.nums hl.ht.2
  have hfn := hx.fb_toNat
  have := hx.st.1; have := hx.st.2.1; have := hx.S12376
  have hW : ∀ w ∈ y.words, WordAt st.data.dmem w.1 8 w.2 := fun w hw ↦
    hl.done.wordAt (fits hx.len4) hx.inv hw fun _ hi ↦ hx.word_off hw hi
  have hJ : ∀ {x : BitVec 64} {v : Nat}, (x, v) ∈ y.words → ∀ i < 8, JF y inputs (x + BitVec.ofNat 64 i) :=
    fun hw _ hi ↦ word_J hw hi
  have hNW : ∀ {x : BitVec 64} {v : Nat}, (x, v) ∈ y.words → NoWrap x 8 := fun hw ↦ (hx.inv.1 _ hw).2.1
  have m0 : (y.w0, a.toNat) ∈ y.words := hx.mem (by simp)
  have m1 : (off y.w0 8, y.v.toNat) ∈ y.words := hx.mem (by simp)
  have m2 : (y.v, y.dst.toNat) ∈ y.words := hx.mem (by simp)
  have m3 : (off y.v 8, y.width) ∈ y.words := hx.mem (by simp)
  have m4 : (off y.v 16, y.len) ∈ y.words := hx.mem (by simp)
  have m5 : (a, h.toNat) ∈ y.words := hx.mem (by simp)
  have m6 : (h, cp.toNat) ∈ y.words := hx.mem (by simp)
  have m7 : (off h 8, cur.length) ∈ y.words := hx.mem (by simp)
  have hmapF : Mapped st.data.dmem (fb m) 12376 := fun i hi ↦ hl.done.2 _ (hx.fb_mapped i hi)
  let env := hT.env st.data [(fb m, 12376), (y.w0, 16), (y.v, 24), (a, 8), (h, 16)] (qv y)
    (Host.addrOf (k + 96)).toBitVec
  have hwf : env.WFRo := by
    refine frame_wf (by intro r h0 hr; simp [hT] at hr ⊢; omega) hmapF hx.fb_nw fun e he ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨FinishCounts.mapped16 (hW _ m0).1 (hW _ m1).1, hx.inv.2.2.2.2.1,
        hx.fr_apart hx.inv.2.2.2.2.1 (by simp) (bytes16 (hJ m0) (hJ m1))⟩
    · exact ⟨GPowers.mapped24 (hW _ m2).1 (hW _ m3).1 (hW _ m4).1, hx.inv.2.2.2.2.2,
        hx.fr_apart hx.inv.2.2.2.2.2 (by simp) (bytes24 (hJ m2) (hJ m3) (hJ m4))⟩
    · exact ⟨(hW _ m5).1, hNW m5, hx.fr_apart (hNW m5) (by simp) (hJ m5)⟩
    · exact ⟨FinishCounts.mapped16 (hW _ m6).1 (hW _ m7).1, hx.nwh,
        hx.fr_apart hx.nwh (by simp) (bytes16 (hJ m6) (hJ m7))⟩
  -- The words the head reads.
  have ev : (Sym.load 1 8 8).eval env = y.v := load_ptr rfl (hW _ m1)
  have ea : (Sym.load 1 0 8).eval env = a := load_ptr (BitVec.add_zero _) (hW _ m0)
  have eh : (Sym.load 3 0 8).eval env = h := load_ptr (BitVec.add_zero _) (hW _ m5)
  have ew : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 512 := by
    rw [load_word rfl (hW _ m3), hx.w512]
  have el : (Sym.load 2 16 8).eval env = BitVec.ofNat 64 y.len := load_word rfl (hW _ m4)
  have ed : (Sym.load 2 0 8).eval env = y.dst := load_ptr (BitVec.add_zero _) (hW _ m2)
  have ec : (Sym.load 4 0 8).eval env = cp := load_ptr (BitVec.add_zero _) (hW _ m6)
  have hlen64 : y.len < 2 ^ 64 := FoldScalarTramp.wordAt_lt (hW _ m4)
  have hstop64 : cl.stop < 2 ^ 64 := by rw [← hx.rdx]; exact (reg m .rdx).isLt
  have er : env.regs .r14 = BitVec.ofNat 64 t := hl.r14
  have hm : Match env hT.S st.data := by
    refine Tpl.match_of ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [hT] at hp)
      (fun p hp ↦ by simp [hT] at hp) (fun p hp ↦ ?_) (fun w hw ↦ by simp [hT] at hw)
      (fun p hp ↦ by simp [hT] at hp)
    · simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show rspOf st.data = fb m + BitVec.ofInt 64 ((8 : Nat) : Int)
        rw [ofInt_lit]; exact hl.sp
      · show reg st.data .rbx = y.w0 + BitVec.ofInt 64 0
        rw [hl.rbx]; exact (BitVec.add_zero _).symm
    · simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ev.trans (BitVec.add_zero _).symm
      · exact ea.trans (BitVec.add_zero _).symm
      · exact eh.trans (BitVec.add_zero _).symm
  -- The values at the call.
  have en : nS.eval env = BitVec.ofNat 64 (nOf y t) := by
    simp only [nS, lenS, wS, ev_ite, ev_not, ev_cmp, ev_bin, ev_reg, el, ew, er]
    rw [len_apply hlen64 (by decide) (by omega)]
    congr 1
    unfold nOf ChunksView.chunk
    rw [hx.w512]
    omega
  have ecur : curS.eval env = cp + BitVec.ofNat 64 (24 * (2048 * t)) := by
    simp only [curS, t3S, t11S, ev_bin, ev_lit, ev_reg, ec, er]
    exact shl11_apply t cp
  have edst : dstS.eval env = dOf y t := by
    simp only [dstS, wS, ev_bin, ev_lit, ev_reg, ed, ew, er]
    rw [ChunksArith.mul_apply, ChunksArith.ptr_apply, dOf, hc1]
  have hcnt : (SBool.cmp .ult .W64 (.reg .r14) cntS).eval env = true := by
    have hv0 : env.vars 0 = BitVec.ofNat 64 (y.len / 512) := rfl
    have hv1 : env.vars 1 = BitVec.ofNat 64 (y.len % 512) := rfl
    simp only [cntS, ev_cmp, ev_bin, ev_lit, ev_var, ev_ite, ev_reg, er, hv0, hv1]
    rw [cnt_apply (by decide) hlen64, ult_ofNat (by omega) (by omega)]
    exact decide_eq_true (by omega)
  -- A leaf after the `div`.
  have hbase0 : env.regions[0]? = some (fb m, 12376) := rfl
  have leaf : ∀ {bad : SBool × Bool} (lf : Leaf), bad.1.eval env ≠ bad.2 → ACase bad lf →
      ∀ st', lf.Holds env k st' →
        Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ PiAt k m y cp t st.data.dmem st') st' := by
    intro bad lf hbad hcase st' ⟨hm', hcs, hpc'⟩
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
    rcases hcase with ⟨hs | hs, hsp⟩ | hb | ⟨hS, hs⟩
    · rw [hs] at hpc'
      exact (to_stop hp wS23 stops.1 hpc' ((hm'.regs .rsp _ hsp).trans (by
        show fb m + BitVec.ofInt 64 ((8 : Nat) : Int) = _; rw [ofInt_lit]))
        (fun i hi ↦ hk' _ (hmapF i hi)) hx.fb_nw).mono fun _ h ↦ .inl h
    · rw [hs] at hpc'
      exact (to_stop hp wS21 stops.1 hpc' ((hm'.regs .rsp _ hsp).trans (by
        show fb m + BitVec.ofInt 64 ((8 : Nat) : Int) = _; rw [ofInt_lit]))
        (fun i hi ↦ hk' _ (hmapF i hi)) hx.fb_nw).mono fun _ h ↦ .inl h
    · exact absurd (mem_of_allOf hcs hb) hbad
    · rw [hS] at hm'
      rw [hs] at hpc'
      obtain ⟨Ldi, Lsi, Ldx, Lcx, L12, L13, Lsp, Lbx, L14, Lmem⟩ := wA_S6
      refine .done _ (.inr ⟨hpc'.1, hpc'.2, ?_, (hm'.regs _ _ Ldi).trans ecur, ?_, ?_,
        (hm'.regs _ _ Lcx).trans en, (hm'.regs _ _ L12).trans en, (hm'.regs _ _ L13).trans edst,
        (hm'.regs _ _ L14).trans er, (hm'.regs _ _ Lbx).trans ?_, fun q hq ↦ ?_, hk',
        hm'.df.trans hl.df⟩)
      · refine (show reg st'.data .rsp = _ from hm'.regs _ _ Lsp).trans ?_
        exact BitVec.add_zero _
      · refine (hm'.regs _ _ Lsi).trans ?_
        simp only [ev_bin, ev_lit, en]
        rw [ChunksArith.mul_apply, Nat.mul_comm]
      · refine (hm'.regs _ _ Ldx).trans ?_
        show fb m + BitVec.ofInt 64 ((32 : Nat) : Int) = _
        rw [ofInt_lit]
      · show y.w0 + BitVec.ofInt 64 0 = y.w0
        exact BitVec.add_zero _
      · refine hm'.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
        rw [Lmem, List.mem_singleton] at hw
        subst hw
        rw [hbase0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega
  have hk64 := hp.1
  refine walk_then hp wH hwf ⟨trivial, trivial, trivial, trivial⟩ hl.pc hm
    ⟨fun st1 ⟨_, hcs, _⟩ ↦ ?_, fun st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_, trivial⟩
  · -- The width is not zero.
    have hc := hcs.1
    simp only [ev_cmp, ev_bin, ev_lit] at hc
    rw [ew, test_ne_zero (by decide) (by decide)] at hc
    exact absurd hc (by decide)
  · -- The 32-bit `div`.
    have hc := hcs.1
    simp only [ev_cmp, ev_bin, ev_lit] at hc
    rw [el, ew, shr_or_eq_zero hlen64 (by decide)] at hc
    obtain ⟨hn32, -⟩ := lt_of_or_lt (of_decide_eq_true hc)
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    obtain ⟨Lax, Ldx, Ldi, -⟩ := wH_S1
    have hax := hm1.regs .rax _ Lax
    have hdi := hm1.regs .rdi _ Ldi
    simp only [ev_un] at hax
    rw [show lenS.eval env = _ from el] at hax
    rw [show wS.eval env = _ from ew] at hdi
    obtain ⟨hq, hrm⟩ := div32_apply (w := 512) hn32 (by decide)
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 0) (j := 1)
      (by have := hk64.slice' 71 1 (by rw [code_length]; decide); rwa [div32_at] at this) hm1
      (by rw [hm1.regs .rdx _ Ldx]; rfl) (by rw [hdi]; exact low_ne_zero32 (by decide) (by decide))
      (by rw [hax, hdi, hq]; rfl) (by rw [hax, hdi, hrm]; rfl)) fun s ⟨hps, hms⟩ ↦ ?_
    refine walk_cases hp wB hwf (fun lf hlf ↦ ?_) hps hms fun lf hlf st2 hH ↦
      leaf lf (by show SBool.eval env cntC ≠ false; rw [show SBool.eval env cntC = true from hcnt]; decide) (wB_cases _ wB lf hlf) st2 hH
    have := wB_ret _ wB lf hlf
    revert this
    rcases lf.stop with _ | ⟨_, i⟩ | _ | _ | _ | _ | _ <;> simp [Ret96, Stop.RetOk]
    intro hi; subst hi; rfl
  · -- The 64-bit `div`.
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    obtain ⟨Lax, Ldx, Ldi, -⟩ := wH_S2
    have hax := hm1.regs .rax _ Lax
    have hdi := hm1.regs .rdi _ Ldi
    rw [show lenS.eval env = _ from el] at hax
    rw [show wS.eval env = _ from ew] at hdi
    obtain ⟨hq, hrm⟩ := div64_apply (w := 512) hlen64 (by decide)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rdi) (i := 0) (j := 1)
      (by have := hk64.slice' 47 1 (by rw [code_length]; decide); rwa [div64_at] at this) hm1
      (by rw [hm1.regs .rdx _ Ldx]; rfl) (by rw [hdi]; exact low_ne_zero64 (by decide) (by decide))
      (by rw [hax, hdi, hq]; rfl) (by rw [hax, hdi, hrm]; rfl)) fun s ⟨hps, hms⟩ ↦ ?_
    refine walk_cases hp wA hwf (fun lf hlf ↦ ?_) hps hms fun lf hlf st2 hH ↦
      leaf lf (by
        show SBool.eval env (.not cntC) ≠ true
        simp only [SBool.eval]; rw [show SBool.eval env cntC = true from hcnt]; decide) (wA_cases _ wA lf hlf) st2 hH
    have := wA_ret _ wA lf hlf
    revert this
    rcases lf.stop with _ | ⟨_, i⟩ | _ | _ | _ | _ | _ <;> simp [Ret96, Stop.RetOk]
    intro hi; subst hi; rfl

end

end

end ProverAsm.Bus.X64.Products.NextLevelTramp
