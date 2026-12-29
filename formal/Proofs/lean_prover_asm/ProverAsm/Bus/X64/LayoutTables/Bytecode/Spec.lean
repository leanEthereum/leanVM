module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Rows
public import ProverAsm.Bus.X64.LayoutTables.Bytecode.W4
public import ProverAsm.Heavy

/-!
# `Flushes::bytecode` meets its contract

From `g1`: `Flushes::pair` (`g1_step`), the drops of `prefix` and of the suffix (`g2_step`, `g3_step`), the free of its
buffer (`g4_step`), the return (`g5_step`). The cuts in order give `bytecode_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GShape cut_usize)
open ProverX64V3Clmul.Verifier.FlushesBytecode

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {ops : List FormRs} {so : FormsShape} {m0 : MachineData}

/-- The tail's facts: the method owns `Bl`, the memory's facts `X`. -/
abbrev TB (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (ops : List FormRs)
    (so : FormsShape) (Bl : List (BitVec 64 × Nat)) (X : MachineData → Prop) :
    (Nat → BitVec 64) → MachineData → Prop := TailP rt σ0 m0 (rwB m0 bP bL lP lL ops so) Bl X

/-- `prefix` at the frame's 40 and the suffix. -/
abbrev XP (m0 : MachineData) (ops : List FormRs) (t0 t1 : Option Node) (sh : FormsShape) (d : MachineData) : Prop :=
  FormSliceAt d.dmem (frB 304 m0 + BitVec.ofNat 64 40) (preB m0) [t0, t1] ∧ XS m0 ops sh d

omit [Host] in
/-- A cut of the tail holds the frame and `free`'s GOT slot. -/
theorem cutT {c : Cut2} (h1 : c.rs = [(17, 304 + 8), (19, 8)]) (h2 : c.labels = [(gotLabel "free", 1)])
    (h3 : c.born = []) (h4 : c.aliases = []) (h5 : c.bounds = []) : FrameCut 304 c :=
  ⟨.inr ⟨h1, by rw [h2]; rfl⟩, h3, h4, h5⟩

/-- **`pair`**, from `g1` to `g2`: the method then owns `prefix`'s trees and the suffix. -/
theorem g1_step (hp : Placed code k) (hpair : PairSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 g1 (HR rt σ0 so m0 (r6 m0 ops)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ t0 t1 sh g',
      AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g2 (TB rt σ0 m0 bP bL lP lL ops so
        ([t0, t1].flatMap formBlocks ++ sh.blocks) (XP m0 ops t0 t1 sh)) g' st') st := by
  have hS : 304 ≤ S := by omega
  have hO := rwB_ok h
  have hP := preC h hS
  have hC := ctxC h hS
  have hAc : FrameCut 304 g1 := cutT rfl rfl rfl rfl rfl
  have hstd : RegsOk 304 2 (σC σ0 so) S m0 g1 g := (hAc.std hA fun i hi => by
    obtain ⟨h1, h2, h3, -⟩ := hO.slot i hi
    exact ⟨h1, fun h => h2 (hP.toX h), h3, not_inRegions_nil⟩).regsOk
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wG1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := g1_regs
  have hr : ∀ (r : Reg64) (q : Nat), wG1.S0.reg r = some (.ptr 0 q) →
      reg st1.data r = frB 304 m0 + BitVec.ofNat 64 q := fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  have hF : HR rt σ0 so m0 (r6 m0 ops) g st1.data :=
    Held.leaf hC hA hA.p hstd (blkIn_none (by decide) rfl) hm (callOk2_within g1_call) (by decide) g1_writes
      (by simp [RecsIn, Tables.GRecs.recs])
  have hkm := keptMine_leaf hC hA (by decide) hm (callOk2_within g1_call) (by decide)
  obtain ⟨hdf, -, -, σ1, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨t0, t1, hsf⟩ : ∃ t0 t1, s.forms = [t0, t1] := by
    have hfl : s.forms.length = 2 := hat.2.2.2.1
    match hv : s.forms, hfl with
    | [t0, t1], _ => exact ⟨t0, t1, rfl⟩
  obtain ⟨sh, sP, sL, hsv⟩ : ∃ sh sP sL, s.vecs = [sh, sP, sL] := by
    have hvl : s.vecs.length = 3 := hat.1.2.1
    match hv : s.vecs, hvl with
    | [sh, sP, sL], _ => exact ⟨sh, sP, sL, rfl⟩
  have hst : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hf0 := (hat.2.2.2.2 0 (by simp) (by rw [hsf]; simp)).1
  have hf1 := (hat.2.2.2.2 1 (by simp) (by rw [hsf]; simp)).1
  have hvS := hat.1.2.2 0 (by simp) (by rw [hsv]; simp)
  have hfP := (hat.1.2.2 1 (by simp) (by rw [hsv]; simp)).1
  have hfL := (hat.1.2.2 2 (by simp) (by rw [hsv]; simp)).1
  simp only [hsf, List.getElem_cons_zero, List.getElem_cons_succ] at hf0 hf1
  simp only [hsv, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hvS hfP hfL
  have hXS : XS m0 ops sh st1.data := ⟨hvS.1, hvS.2 (by simp)⟩
  have hblk : (([] : List (BitVec 64 × Nat)) ++ s.blocks (r6 m0 ops)).Perm
      ((sP.blocks ++ sL.blocks) ++ ([t0, t1].flatMap formBlocks ++ sh.blocks)) := by
    refine List.perm_iff_count.mpr fun a => ?_
    simp only [GShape.blocks, Tables.tabsBlocks, hst, hsv, hsf, Bool.false_eq_true, ite_false, Option.isSome_none,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.count_append]
    omega
  have hXP : ∀ d2 : MachineData, Agree st1.data.dmem d2.dmem (([t0, t1].flatMap formBlocks ++ sh.blocks) ++ []) →
      Same st1.data.dmem d2.dmem (frB 304 m0) (frB 304 m0) (304 + 8) → XP m0 ops t0 t1 sh d2 := fun d2 hag hfr => by
    rw [List.append_nil] at hag
    have hs : ∀ j, j + 24 ≤ 48 → Same st1.data.dmem d2.dmem (off (frB 304 m0 + BitVec.ofNat 64 40) j)
        (off (frB 304 m0 + BitVec.ofNat 64 40) j) 24 := fun j hj i hi => by
      rw [off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hfr _ (by omega)
    refine ⟨⟨rfl, fun i hi hi' => ?_⟩, hXS.move hag (fun x hx => List.mem_append_right _ hx) (same136 hfr)⟩
    match i, hi with
    | 0, _ =>
      exact FormAt.move (by simpa [off] using hf0) (hs 0 (by omega))
        (hag.mono fun x hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨t0, by simp, hx⟩))
    | 1, _ =>
      refine FormAt.move ?_ (hs 24 (by omega))
        (hag.mono fun x hx => List.mem_append_left _ (List.mem_flatMap.mpr ⟨t1, by simp, hx⟩))
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hf1
  refine Eventually.mono (tail_pair (A := g1) (B := g2) (p := 2) (oP := 184) (oL := 232) hpair hP hO (ctxB h hS) hSr hAc
    (cutT rfl rfl rfl rfl rfl) (by decide) hA hm hpc g1_call (by decide +kernel) (by simp) (by simp)
    ((hr .rsp 0 hr1).trans (BitVec.add_zero _)) ((hm.regs .rdi _ hr2).trans (hA.fixed.regs .rdi)) (hr .rsi 184 hr3)
    (hr .rdx 232 hr4) hdf hrt (hperm.trans (hblk.append_right _)) (fun x hx => hnb x (hblk.mem_iff.mpr hx)) hfP hfL hkm
    hXP) fun st2 h => h.imp_right fun ⟨g', h⟩ => ⟨t0, t1, sh, g', ?_⟩
  rw [List.append_nil] at h
  exact h

/-- The suffix's words that a cut of the tail knows: its capacity, address and length. -/
theorem suf_words {R : Rw} {Bl : List (BitVec 64 × Nat)} {X : MachineData → Prop} {c : Cut2} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k 304 S σ0 m0 R c (TailP rt σ0 m0 R Bl X) g st) {b : Buf} {l : Nat}
    (hX : X st.data → VecHdrAt st.data.dmem (frB 304 m0 + BitVec.ofNat 64 136) b l) (hc : ∀ w ∈ sufW, w ∈ c.words)
    (hb : (c.regions g)[0]? = some (frB 304 m0, 304 + 8)) :
    (g 42).toNat = b.cap ∧ g 40 = b.ptr ∧ (g 41).toNat = l := by
  obtain ⟨_, _, _, _, _, hT⟩ := hA.p
  obtain ⟨h0, h8, h16, -⟩ := hX hT.p
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h8 h16
  have hu : ∀ {o j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ sufW →
      UsizeAt st.data.dmem (frB 304 m0 + BitVec.ofNat 64 o) (g j).toNat := fun hw => cut_usize hA (hc _ hw) hb
  exact ⟨Tables.UsizeAt.unique (hu (o := 136) (by simp [sufW])) h0,
    BitVec.eq_of_toNat_eq (Tables.UsizeAt.unique (hu (o := 144) (by simp [sufW])) h8),
    Tables.UsizeAt.unique (hu (o := 152) (by simp [sufW])) h16⟩

/-- **The drop of `prefix`**, from `g2` to `g3`. -/
theorem g2_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {t0 t1 : Option Node} {sh : FormsShape} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g2 (TB rt σ0 m0 bP bL lP lL ops so
      ([t0, t1].flatMap formBlocks ++ sh.blocks) (XP m0 ops t0 t1 sh)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g3
      (TB rt σ0 m0 bP bL lP lL ops so sh.blocks (XS m0 ops sh)) g' st') st := by
  have hO := rwB_ok h
  have hAc : FrameCut 304 g2 := cutT rfl rfl rfl rfl rfl
  have hstd := hAc.std hA hO.slot
  have hb0 := hstd.frame' (k := k) (d := st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wG2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := g2_regs
  have hw := g2_writes
  rw [Bool.and_eq_true] at hw
  refine tail_drop (A := g2) (B := g3) (q := 2) (fs := preB m0) (ns := [t0, t1]) (Xr := XS m0 ops sh) hdrop hO
    (ctxB h (by omega)) hSr hAc (cutT rfl rfl rfl rfl rfl) (by decide) hA hm hpc g2_call (by decide +kernel) hr1
    (.refl _)
    (by simp) (.inl ⟨40, by decide, by simp, rfl⟩) ((hm.regs .rdi _ hr2).trans (hstd.ptr 40))
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]; rfl) (fun hX hag => ⟨⟨rfl, fun i hi hi' => ?_⟩, ?_⟩)
    fun d2 hX hag hfr => hX.move hag (fun x hx => hx) (same136 hfr)
  · refine (hX.1.2 i hi hi').move (fun j hj => ?_) (hag.mono fun x hx =>
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩))
    have hi : i < 2 := hi
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact untouched_same hm hb0 (o := 40) (n := 48) (by decide) hw.1 (24 * i + j) (by omega)
  · exact hX.2.move hag (fun x hx => List.mem_append_right _ hx) (untouched_same hm hb0 (by decide) hw.2)

/-- **The drop of the suffix**, from `g3` to `g4`. -/
theorem g3_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {sh : FormsShape} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g3
      (TB rt σ0 m0 bP bL lP lL ops so sh.blocks (XS m0 ops sh)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g4
      (TB rt σ0 m0 bP bL lP lL ops so [(sh.buf.ptr, 24 * sh.buf.cap)]
        fun d => VecHdrAt d.dmem (frB 304 m0 + BitVec.ofNat 64 136) sh.buf (sufB m0 ops).length) g' st') st := by
  have hO := rwB_ok h
  have hAc : FrameCut 304 g3 := cutT rfl rfl rfl rfl rfl
  have hstd := hAc.std hA hO.slot
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨-, h40, h41⟩ := suf_words hA (fun hX => hX.1.1) (by decide) hstd.frame
  obtain ⟨hb, hle, -⟩ : sh.buf.block 24 = [(sh.buf.ptr, 24 * sh.buf.cap)] ∧
      24 * (sufB m0 ops).length ≤ 24 * sh.buf.cap ∧ sh.buf.cap ≠ 0 := by
    obtain ⟨_, _, _, _, _, hT⟩ := hA.p
    exact buf_block hT.p.1 (List.cons_ne_nil _ _)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wG3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := g3_regs
  refine tail_drop (A := g3) (B := g4) (q := 2) (fs := sufB m0 ops) (ns := sh.forms)
    (Xr := fun d => VecHdrAt d.dmem (frB 304 m0 + BitVec.ofNat 64 136) sh.buf (sufB m0 ops).length) hdrop hO
    (ctxB h (by omega)) hSr hAc (cutT rfl rfl rfl rfl rfl) (by decide) hA hm hpc g3_call (by decide +kernel) hr1 ?_
    (Nat.succ_pos _) (.inr ⟨(sh.buf.ptr, 24 * sh.buf.cap), List.mem_singleton_self _, rfl, hle⟩)
    ((hm.regs .rdi _ hr2).trans h40) ((congrArg BitVec.toNat (hm.regs .rsi _ hr3)).trans h41)
    (fun hX hag => ⟨?_, ?_⟩) fun d2 hX _ hfr => VecHdrAt.move hX (same136 hfr)
  · rw [FormsShape.blocks, hb]
    exact List.perm_append_comm
  · refine slice_move ⟨hX.1.2.1, hX.1.2.2⟩ hag (n := 24 * sh.buf.cap) ?_ hle fun x hx => List.mem_append_right _ hx
    exact List.mem_append_left _ (by rw [hb]; exact List.mem_singleton_self _)
  · exact VecHdrAt.move hX.1.1 (untouched_same hm hb0 (by decide) g3_writes)

/-- **The free of the suffix's buffer**, from `g4` to `g5`: its capacity is not zero. -/
theorem g4_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {sh : FormsShape} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g4
      (TB rt σ0 m0 bP bL lP lL ops so [(sh.buf.ptr, 24 * sh.buf.cap)]
        fun d => VecHdrAt d.dmem (frB 304 m0 + BitVec.ofNat 64 136) sh.buf (sufB m0 ops).length) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g5
      (TB rt σ0 m0 bP bL lP lL ops so [] fun _ => True) g' st') st := by
  have hO := rwB_ok h
  have hAc : FrameCut 304 g4 := cutT rfl rfl rfl rfl rfl
  obtain ⟨h42, h40, -⟩ := suf_words hA (fun hX => hX) (by decide) (hAc.std hA hO.slot).frame
  have hc0 : (g 42).toNat ≠ 0 := by
    obtain ⟨_, _, _, _, _, hT⟩ := hA.p
    have h1 : (sufB m0 ops).length ≤ sh.buf.cap := hT.p.2.2.2.1
    rw [List.length_cons] at h1
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wG4 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · refine absurd ?_ hc0
    have h1 : CmpOp.apply .eq .W64 (g 42) (BitVec.ofNat 64 0) = true := hc.1
    rw [eq64, beq_iff_eq] at h1
    rw [h1]
    rfl
  · obtain ⟨hr1, hr2⟩ := g4_regs
    exact tail_free (A := g4) (B := g5) (q := 2) (x := (sh.buf.ptr, 24 * sh.buf.cap)) (Xr := fun _ => True) hfree hO
      (ctxB h (by omega)) hSr hAc (cutT rfl rfl rfl rfl rfl) (by decide) hA hm hpc g4_call (by decide +kernel) hr1
      (.refl _) ((hm.regs .rdi _ hr2).trans h40) (fun _ _ => trivial) fun _ _ _ _ => trivial

/-- **The return**, from `g5`. -/
theorem g5_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtTail k 304 S σ0 m0 (rwB m0 bP bL lP lL ops so) g5
      (TB rt σ0 m0 bP bL lP lL ops so [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      BytecodePost rt S σ0 bP bL lP lL ops so m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wG5 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  exact tail_exit (A := g5) (rwB_ok h) (ctxB h hS) (cutT rfl rfl rfl rfl rfl) hA hm hpc g5_exit (by decide) g5_within

omit [Host] in
/-- `bytecode`'s stack holds a `concat`'s. -/
theorem stack_cat (hS : bytecodeStack Sr 0 ≤ S) : concatFormsStack Sr 0 + 304 ≤ S ∧ Sr + 304 ≤ S := by
  have h1 : concatFormsStack Sr 0 ≤ countedClosureStack Sr 0 := by
    unfold concatFormsStack countedClosureStack
    omega
  have h2 : Sr ≤ countedClosureStack Sr 0 := by
    unfold countedClosureStack specExtendStack
    omega
  exact ⟨Nat.le_trans (Nat.add_le_add_right h1 304) hS, Nat.le_trans (Nat.add_le_add_right h2 304) hS⟩

/-- **`Flushes::bytecode` meets its contract**, with `malloc`'s, `free`'s, `E`'s `mul`'s and `square`'s, `col`'s,
`concat`'s, `counted`'s, `Flushes::pair`'s and `drop_glue::<[Form]>`'s contracts for `Sr` bytes of stack. -/
theorem bytecode_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hmul : EMulSpec Sr)
    (hsq : ESquareSpec Sr) (hcol : ColSpec rt Sr) (hcat : ConcatFormsSpec rt Sr) (hcnt : CountedClosureSpec rt Sr)
    (hpair : PairSpec rt Sr) (hdrop : DropFormsSpec rt Sr) : BytecodeSpec rt Sr := by
  intro S σ0 bP bL lP lL ops so hS m0 h
  have hSc : countedClosureStack Sr 0 + 304 ≤ S := hS
  obtain ⟨hSa, hSr⟩ := stack_cat hS
  have hS0 : 304 ≤ S := Nat.le_trans (Nat.le_add_left _ _) hSr
  rw [show Kraken.label! bytecodeLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr h) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  -- `gpow(opcode)`
  refine Eventually.bind (p := fun st => ∃ g', AtF k 304 S σ0 m0 e0 (HB rt σ0 m0 (PE m0)) g' st)
    (Eventually.bind (b1_step hp h hS0 hA) fun st h1 => ?_) fun st ⟨g, hA⟩ => ?_
  · obtain h1 | ⟨g, hA⟩ := h1
    · exact .done _ h1
    · exact loop hp hmul hsq hSr h _ g st hA rfl
  -- the suffix
  refine Eventually.bind (e0_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (e1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (e2_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (e3_step hp hcat hSa h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  obtain ⟨p1, t1, sh, hA⟩ := c1_own h hS0 hA
  refine Eventually.bind (c1_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c2_step hp hfree hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c3_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c4_step hp hfree hSr h hA) fun st ⟨g, hA⟩ => ?_
  -- the rows
  refine Eventually.bind (d0_step hp hmal hSr h (d0_held hA)) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (d1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (d2_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (d3_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (d4_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (d5_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (d6_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (d7_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (d8_step hp hcol hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (f1_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (f2_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f3_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (f4_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f5_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (f6_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (f7_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  -- the tail
  refine Eventually.bind (g1_step hp hpair hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨t0, t1, sh, g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (g2_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (g3_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (g4_step hp hfree hSr h hA) fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (g5_step hp h hS0 hA) fun _ h => .inl h

end

#guard_axioms bytecode_spec

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
