module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Pow
public import ProverAsm.Bus.X64.LayoutTables.Bytecode.W2
public import ProverAsm.Bus.X64.LayoutTables.Recs.Vec

/-!
# `Flushes::bytecode`: the suffix

From `e0`: `constant(gpow(opcode))` in its buffer and the two vectors on the frame (`e0_step` to `e2_step`), their
`concat` into the frame's 136 (`e3_step`). Then the operands' blocks are the method's to free (`c1_own`): the first
vector and `operands` dropped (`c1_step` to `c4_step`), the suffix the only record left (`d0_held`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP formWr hasWord wroteLen usize_has cut_usize
  constNode constNode_blocks)
open ProverX64V3Clmul.Verifier.FlushesBytecode

set_option Elab.async false

@[expose] public section

/-- `operands`' three words, the ghosts 31 to 33. -/
def PO (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 31 = word m0.dmem (off (reg m0 .r8) 0) ∧ g 32 = word m0.dmem (off (reg m0 .r8) 8) ∧
    g 33 = word m0.dmem (off (reg m0 .r8) 16)

/-- The first vector's shape, the suffix's: the records' first and second vectors. -/
abbrev v0 (s : GShape) : FormsShape := s.vecs.headD ⟨⟨0, 8⟩, []⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc Sr H : Nat} {σ0 σ : RtState} {bP bL : Buf} {lP lL : Nat}
  {ops : List FormRs} {so : FormsShape} {m0 d1 : MachineData}

/-! ## The first vector -/

/-- **`malloc(544)`**, from `e0` to `e1`: the constant's leaf null or a new block. -/
theorem e0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 e0 (HB rt σ0 m0 (PE m0)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 e1
      (fun g d => HMal rt σ0 m0 304 (PE m0) (rB [] [] []) [(g 50, 24)] 51 544 g d) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := e0_regs
  exact a_mal (padF := fun g => [(g 50, 24)]) (A := e0) (B := e1) (σs := []) (j := 51) (N := 8) (p := 9)
    (P := PE m0) (r := rB [] [] []) hmal (ctxB h hS) hSr (by decide) rfl rfl (hA.reP hA.p) (regsB h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs0) (bl := [(50, 24)]) rfl rfl (by decide) (by decide) hL) hm hpc e0_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) rfl (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `e1` to `e2`: a null block stops at `handle_alloc_error`; a block is region 9. -/
theorem e1_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 e1
      (fun g d => HMal rt σ0 m0 304 (PE m0) (rB [] [] []) [(g 50, 24)] 51 544 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S σ0 m0 e2
      (fun g d => Held rt σ0 m0 304 (PE m0) (rB [] [] []) [(g 50, 24), (g 51, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hB := held_blk (A := e1) (B := e2) (ctxB h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsB h hS hA (by decide)) hA.p hnz (blk1 rfl rfl) hm hpc e1_edge e1_within
    (by decide) (alignB h hS (c := e2) (g := gOf [] (e1.envAt k g st.data)) (show g 17 = _ from base17 hA) rfl
      (os := [88]) (by simp))
  exact ⟨_, hB.reP hB.p⟩

/-- **`constant(v)` built inline** in region `rf` at `o`, its leaf region `rl`, `v`'s limbs the ghosts 24 to 26. -/
theorem inline_constG {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 304 S σ0 m0 A P g st) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy d1)
    {bf bl : BitVec 64} {rf o rl nf : Nat} (hbf : (A.envAt k g st.data).regions[rf]? = some (bf, nf))
    (ho : o + 24 ≤ nf) (hbl : (A.envAt k g st.data).regions[rl]? = some (bl, 544))
    (hw : (formWr rf o rl ++ constG rl).all (hasWord A Sy) = true) (hlen : wroteLen Sy rl = true) :
    FormAt d1.dmem (bf + BitVec.ofNat 64 o) (constant (acc g)) (some (constNode bl (acc g))) ∧
      UsizeAt d1.dmem (bf + BitVec.ofNat 64 (o + 8)) 0 := by
  have hnwl := hA.wf.noWrap rl bl 544 hbl
  have hW : ∀ w ∈ formWr rf o rl ++ constG rl, hasWord A Sy w = true := List.all_eq_true.mp hw
  have hpl : (Sym.ptr rl 0).eval (A.envAt k g st.data) = bl := by
    show (A.envAt k g st.data).base rl + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hbl]
    exact BitVec.add_zero _
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval (A.envAt k g st.data)).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  -- the leaf's words
  have lw : ∀ (off : Nat) (v : Sym), off + 8 ≤ 544 → (⟨rl, off, 8, v⟩ : Write) ∈ constG rl →
      UsizeAt d1.dmem (bl + BitVec.ofNat 64 off) (v.eval (A.envAt k g st.data)).toNat := fun off v hoff hmem =>
    usize_has (w := ⟨rl, off, 8, v⟩) hA hm (hW _ (by simp [hmem])) hbl hoff
  have l0 := lw 0 (.lit 0) (by omega) (by simp [constG])
  have l8 := lw 8 (.lit 0) (by omega) (by simp [constG])
  have l16 := lw 16 (.lit 8) (by omega) (by simp [constG])
  have l24 := lw 24 (.lit 0) (by omega) (by simp [constG])
  rw [hlit _ (by decide)] at l0 l8 l16 l24
  have val : ∀ (off j : Nat), off + 8 ≤ 544 → (⟨rl, off, 8, .var j⟩ : Write) ∈ constG rl →
      ∀ i < 8, d1.dmem.get? (bl + BitVec.ofNat 64 (off + i)) = some (byteOf (g j) i) := fun off j hoff hmem i hi => by
    have := bytes_of_usizeAt (lw off (.var j) hoff hmem) i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this]
    show some (byteOf (BitVec.ofNat 64 (g j).toNat) i) = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the form's words
  have fw : ∀ (j : Nat) (v : Sym), j ≤ 16 → (⟨rf, o + j, 8, v⟩ : Write) ∈ formWr rf o rl →
      UsizeAt d1.dmem (bf + BitVec.ofNat 64 (o + j)) (v.eval (A.envAt k g st.data)).toNat := fun j v hj hmem =>
    usize_has (w := ⟨rf, o + j, 8, v⟩) hA hm (hW _ (by simp [hmem])) hbf (by simp only; omega)
  have f0 := fw 0 (.ptr rl 0) (by omega) (by simp [formWr])
  have f8 := fw 8 (.lit 0) (by omega) (by simp [formWr])
  have f16 := fw 16 (.lit 1) (by omega) (by simp [formWr])
  rw [Nat.add_zero, hpl] at f0
  rw [hlit 0 (by decide)] at f8
  rw [hlit 1 (by decide)] at f16
  -- the leaf's length
  have hl538 : ∀ t < 2, d1.dmem.get? (bl + BitVec.ofNat 64 (538 + t)) = some (byteOf (BitVec.ofNat 64 1) t) :=
    fun t ht => by
      have := bytes_at hm hbl (off := 538) (by omega) (w := 2) (v := .lit 1) (fun t ht => by
        have := List.all_eq_true.mp hlen t (List.mem_range.mpr ht)
        simpa using this) t ht
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hnv : NoWrap (bl + BitVec.ofNat 64 272) 24 := by
    unfold NoWrap at hnwl ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hv : EsAt d1.dmem (bl + BitVec.ofNat 64 272) [acc g] :=
    esAt_ofWords hnv (val 272 24 (by omega) (by simp [constG])) (val 280 25 (by omega) (by simp [constG]))
      (val 288 26 (by omega) (by simp [constG]))
  have hnode := Term.leafAt (d := d1.dmem) (a := bl) (key := ⟨0, 8⟩) (ks := []) (v := acc g) l0
    ⟨⟨l8, by rw [Term.off_add]; exact l16, by rw [Term.off_add]; exact l24, le_refl _, by decide, by decide,
      by decide⟩, fun i h => absurd h (Nat.not_lt_zero _)⟩ hv hl538
  exact ⟨Term.formAt_words f0 f8 f16 hnode (by simp [constant, FormRs.term])
    (by simp [constNode, Term.leaf_entries, constant, FormRs.term]), f8⟩

/-- The records after the two vectors: the first one, of height `0`. -/
abbrev r1 (m0 : MachineData) : GRecs := rB [] [(40, [cstB m0])]

/-- **The first vector a record**, in the leaf from `e2`. -/
theorem e2_held (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 304 S σ0 m0 e2
      (fun g d => Held rt σ0 m0 304 (PE m0) (rB [] [] []) [(g 50, 24), (g 51, 544)] g d) g st)
    (hm : Match (e2.envAt k g st.data) wE2.S0 d1) : Held rt σ0 m0 304 (PE m0) (r1 m0) [] g d1 := by
  have hbl : BlkIn 8 e2 g [(g 50, 24), (g 51, 544)] :=
    mk_blkIn (rs0 := rs0) (bl := [(50, 24), (51, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx
  obtain ⟨hf, hh⟩ := inline_constG hA hm (rf := 8) (o := 0) (rl := 9) (bf := g 50) (bl := g 51) (nf := 24) rfl
    (by decide) rfl e2_const e2_len
  have hF := Held.opsVec (r0 := rB [] [] []) (fs0 := []) (ops := []) (padK := []) (oV := 40) (rb := 8) (gb := g 50)
    (tl := some (constNode (g 51) (acc g))) (N := 8) (ctxB h hS) hA hA.p (regsB h hS hA (by decide)) hbl hm
    (edgeOk2_within e2_edge) (by decide) rfl (by decide) rfl (by rw [constNode_blocks (g 51) (acc g)]; exact .refl _)
    nofun
    hf hh rfl rfl nofun (by decide) e2_vec (by decide) (by decide)
  have hF2 := hF.setHz (hz := [8, 40, 64, 136, 208]) (by unfold GRecs.HzOk; simp)
  have he : acc g = gpowRs (reg m0 .rcx).toNat := hA.p.2.1
  rw [he] at hF2
  exact hF2

/-- **The two vectors on the frame**, from `e2` to `e3`. -/
theorem e2_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S σ0 m0 e2
      (fun g d => Held rt σ0 m0 304 (PE m0) (rB [] [] []) [(g 50, 24), (g 51, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S σ0 m0 e3 (Held rt σ0 m0 304 (PO m0) (r1 m0) []) g' st')
      st := by
  have hbl : BlkIn 8 e2 g [(g 50, 24), (g 51, 544)] :=
    mk_blkIn (rs0 := rs0) (bl := [(50, 24), (51, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx
  have hld : ∀ o, o + 8 ≤ 24 → (e2.envAt k g st.data).load 1 o 8 = word m0.dmem (off (reg m0 .r8) o) := fun o ho =>
    addr_load (ctxB h hS) (hdr_ok h) hA (by decide) (ra := 1)
      (congrArg (fun b => some (b, 24)) (hA.fixed.regs .r8)) ho
  have hh := fun d1 hm => e2_held h hS hA (d1 := d1) hm
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hF := hh _ hm
  have hB := held_edge (N := 8) (p := 8) (B := e3) (P := Held rt σ0 m0 304 (PO m0) (r1 m0) []) (by decide) rfl hA hnb
    (Arith.blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc e2_edge (by decide +kernel) nofun
    ⟨hF.1, ⟨hld 0 (by decide), hld 8 (by decide), hld 16 (by decide)⟩, hF.2.2⟩
  exact .done _ ⟨_, hB⟩

/-! ## `concat` -/

/-- `operands`' words are its header. -/
theorem ops_words (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    word m0.dmem (off (reg m0 .r8) 0) = BitVec.ofNat 64 so.buf.cap ∧ word m0.dmem (off (reg m0 .r8) 8) = so.buf.ptr ∧
      word m0.dmem (off (reg m0 .r8) 16) = BitVec.ofNat 64 ops.length := by
  obtain ⟨h0, h8, h16, -⟩ := h.2.2.1.1
  refine ⟨word_of_usizeAt (by simpa [off] using h0), ?_, word_of_usizeAt h16⟩
  rw [word_of_usizeAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte of `operands`' blocks is as at the entry. -/
theorem ops_agree (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) (hkm : KeptMine σ0 S m0 d1) :
    Agree m0.dmem d1.dmem so.blocks := fun _ ⟨_, hx, hin⟩ => lab_kept (ctxB h hS) hkm (opsBlk h hx).2 hin

/-- **`operands` moved to the frame's 64**, from the frame's words. -/
theorem ops_moved (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) (hkm : KeptMine σ0 S m0 d1)
    (hw : ∀ j < 3, UsizeAt d1.dmem (frB 304 m0 + BitVec.ofNat 64 (64 + 8 * j))
      (word m0.dmem (off (reg m0 .r8) (8 * j))).toNat) :
    FormsAt d1.dmem (frB 304 m0 + BitVec.ofNat 64 64) ops so ∧ HeightsAt d1.dmem so.buf.ptr ops.length H := by
  have hb := moved_bytes (d := d1.dmem) (b := frB 304 m0) (o := 64) (hdr_ok h).1 fun j hj t ht => by
    have := bytes_of_usizeAt (hw j hj) t ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hs : Same m0.dmem d1.dmem (reg m0 .r8) (frB 304 m0 + BitVec.ofNat 64 64) 24 := fun i hi => by
    rw [← hb i hi, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hag := ops_agree h hS hkm
  exact ⟨h.2.2.1.move hs hag, Tables.HeightsAt.move_forms h.2.2.1 hag h.2.2.2.2.2.1⟩

/-- **`concat`'s precondition** at a callee entered at the frame's base. -/
theorem concat_pre (h : BytecodePre rt S 0 σ0 bP bL lP lL ops so m0) (hSr : Sc + 304 ≤ S)
    (hrsp : rspOf d1 = frB 304 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {fa : List FormRs} {sa : FormsShape}
    (hfa : FormsAt d1.dmem (frB 304 m0 + BitVec.ofNat 64 40) fa sa) (hha : HeightsAt d1.dmem sa.buf.ptr fa.length 0)
    (hw : ∀ j < 3, UsizeAt d1.dmem (frB 304 m0 + BitVec.ofNat 64 (64 + 8 * j))
      (word m0.dmem (off (reg m0 .r8) (8 * j))).toNat)
    (hN : ∀ x ∈ sa.blocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hNp : sa.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) (hlive0 : ∀ x ∈ σ0.live, x ∈ σ.live)
    (hrdi : reg d1 .rdi = frB 304 m0 + BitVec.ofNat 64 136) (hrsi : reg d1 .rsi = frB 304 m0 + BitVec.ofNat 64 40) :
    ConcatFormsPre rt Sc 0 σ fa ops sa so d1 := by
  have hS : 304 ≤ S := by omega
  have hC := ctxB h hS
  obtain ⟨h16', hret⟩ := ret_callee hC h.1.2.2.1 (by decide) hrt hrsp
  obtain ⟨hfo, hho⟩ := ops_moved h hS hkm hw
  have hNpos : ∀ x ∈ sa.blocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hN x hx).1, (hN x hx).2, blocks_pos sa x hx⟩
  have hws : ∀ w ∈ [((136 : Nat), 24), (40, 48)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 304 + 8 ∧ 0 < w.2 := by simp
  have hwp : [((136 : Nat), 24), (40, 48)].Pairwise fun w w' : Nat × Nat =>
    w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by simp
  obtain ⟨hmapG, hno, -, -⟩ := callee_env hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp
  have hD := disj_mix hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp (E := so.blocks)
    (fun e he => ⟨(opsBlk h he).2, blocks_pos so e he⟩) (ops_pw h)
  have hfa' : frameAreas 304 m0 [(136, 24), (40, 48)] = [(reg d1 .rdi, 24), (reg d1 .rsi, 48)] := by
    rw [hrdi, hrsi]; rfl
  rw [hfa'] at hmapG hno hD
  unfold ConcatFormsPre
  refine ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, h16', hret, by rw [hrsi]; exact hfa, ?_, hha, hho, fun x hx => ?_,
    (hmapG _ (List.mem_cons_self ..)).1, (hmapG _ (List.mem_cons_self ..)).2, hno, ?_⟩
  · rw [hrsi, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfo
  · have hl : x ∈ σ.live := by
      rcases List.mem_append.mp hx with hx | hx
      exacts [(hN x hx).1, hlive0 x (opsBlk h hx).1]
    exact ⟨hl, (hrt.rtAt.2.1.2.2 x hl).1, (hrt.rtAt.2.1.2.2 x hl).2.1⟩
  · exact disjoint_perm hD (List.Perm.append_left _ (List.Perm.cons _ List.perm_append_comm))

/-- The records after `concat`. -/
abbrev r2 (m0 : MachineData) (ops : List FormRs) : GRecs := rB [] ([(40, [cstB m0])] ++ [(136, sufB m0 ops)])

/-- **`[vec![constant(gpow(opcode))], operands].concat()`**, from `e3` to `c1`: the suffix a record at the frame's
136. -/
theorem e3_step (hp : Placed code k) (hcat : ConcatFormsSpec rt Sr) (hSc : concatFormsStack Sr 0 + 304 ≤ S)
    (h : BytecodePre rt S 0 σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 e3 (Held rt σ0 m0 304 (PO m0) (r1 m0) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S σ0 m0 c1
      (Held rt σ0 m0 304 (PO m0) (r2 m0 ops) []) g' st') st := by
  have hS : 304 ≤ S := by omega
  have hC := ctxB h hS
  have hstd := regsB h hS hA (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := e3_regs
  have hwi := callOk2_within e3_call
  have hF : Held rt σ0 m0 304 (PO m0) (r1 m0) [] g st1.data :=
    Held.leaf hC hA hA.p hstd (blkIn_none (by decide) rfl) hm hwi (by decide)
      (by simpa [GRecs.recs] using e3_writes) (by simp [RecsIn, GRecs.recs])
  have hkm := keptMine_leaf hC hA (by decide) hm hwi (by decide)
  have hrdi : reg st1.data .rdi = frB 304 m0 + BitVec.ofNat 64 136 := (hm.regs .rdi _ hr2).trans (hstd.ptr 136)
  have hrsi : reg st1.data .rsi = frB 304 m0 + BitVec.ofNat 64 40 := (hm.regs .rsi _ hr3).trans (hstd.ptr 40)
  obtain ⟨h31, h32, h33⟩ := hA.p.2.1
  have hw : ∀ j < 3, UsizeAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 (64 + 8 * j))
      (word m0.dmem (off (reg m0 .r8) (8 * j))).toNat := fun j hj => by
    have hu : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ vecW ++ opsW → o + 8 ≤ 304 + 8 →
        UsizeAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 o) (v.eval (e3.envAt k g st.data)).toNat := fun hw' ho =>
      usize_has hA hm (List.all_eq_true.mp e3_words _ hw') (hstd.frame' (k := k) (d := st.data)) ho
    match j, hj with
    | 0, _ => exact h31 ▸ hu (o := 64) (v := .var 31) (by simp [opsW]) (by decide)
    | 1, _ => exact h32 ▸ hu (o := 72) (v := .var 32) (by simp [opsW]) (by decide)
    | 2, _ => exact h33 ▸ hu (o := 80) (v := .var 33) (by simp [opsW]) (by decide)
  refine held_call (l := concatFormsLabel) (B := c1) (σs := []) (res := []) (N := 8) (p := 7) (padF := fun _ => [])
    (r := r1 m0) (rk := r1 m0) (r' := r2 m0 ops) (ws := [(136, 24)])
    (Pc := fun σ s => ConcatFormsPre rt (concatFormsStack Sr 0) 0 σ [cstB m0] ops (v0 s) so)
    (Qc := fun σ _ => ConcatFormsPost rt (concatFormsStack Sr 0) 0 σ [cstB m0] ops)
    (fun σ s => hcat _ 0 σ _ _ _ _ (le_refl _)) hC hSc (by decide) rfl hA hstd hm hpc hF (by simp) e3_call
    (by decide +kernel) hr1 (by simp [GRecs.recs]) (by simp [RecsIn, GRecs.recs]) (fun _ _ hq => nomatch hq)
    (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun s hat => ⟨s, [], [], hat, .refl _, blkIn_none (by decide) rfl, fun σ d2 hq => ?_⟩) (Q := PO m0)
    fun d2 => ⟨h31, h32, h33⟩
  · obtain ⟨sa, hsv⟩ : ∃ sa, s.vecs = [sa] := List.length_eq_one_iff.mp hat.1.2.1
    have hst : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
    have hsf : s.forms = [] := List.length_eq_zero_iff.mp hat.2.2.2.1
    have hv := hat.1.2.2 0 (by simp) (by rw [hsv]; simp)
    simp only [hsv, List.getElem_cons_zero] at hv
    have hblk : ([] : List (BitVec 64 × Nat)) ++ s.blocks (r1 m0) = sa.blocks := by
      simp [GShape.blocks, Tables.tabsBlocks, hst, hsv, hsf]
    rw [hblk] at hperm hnb
    show ConcatFormsPre rt _ 0 σ _ _ (s.vecs.headD _) so st1.data
    rw [hsv, List.headD_cons]
    exact concat_pre h hSc hrsp1 hk0 hrt hkm hdf hv.1 (hv.2 (by simp)) hw
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ hx), hnb x hx⟩) (Tables.live_pairwise hrt hperm)
      (fun x hx => hperm.mem_iff.mpr (List.mem_append_right _ hx)) hrdi hrsi
  · obtain ⟨σ', sh, hpost, hform, hH, hNB, hno, hdf2, hhk⟩ := hq
    rw [hrdi] at hform
    refine ⟨σ', _, _, hpost.give _, fun a h => .inl ⟨(136, 24), List.mem_singleton_self _, by rw [← hrdi]; exact h⟩,
      fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
      ⟨[], _, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
      fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk, fun _ hat2 => ?_⟩
    have hne : ∀ f ∈ [cstB m0] ++ ops, f.terms ≠ [] := fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · rw [List.mem_singleton.mp hf]
        simp [constant, FormRs.term]
      · exact h.2.2.2.2.1 f hf
    obtain ⟨h1, h2⟩ := hat2.pushVec (o := 136) hform fun _ => hH hne
    exact ⟨_, h1, h2⟩

/-! ## The operands' blocks the method's to free -/

/-- The first vector's buffer `p1` and `operands`' words, the ghosts 43 and 31 to 33. -/
def PC (p1 : BitVec 64) (ops : List FormRs) (so : FormsShape) (g : Nat → BitVec 64) : Prop :=
  g 43 = p1 ∧ g 31 = BitVec.ofNat 64 so.buf.cap ∧ g 32 = so.buf.ptr ∧ g 33 = BitVec.ofNat 64 ops.length

/-- The suffix at the frame's 136, its forms of height `0`. -/
def XS (m0 : MachineData) (ops : List FormRs) (sh : FormsShape) (d : MachineData) : Prop :=
  FormsAt d.dmem (frB 304 m0 + BitVec.ofNat 64 136) (sufB m0 ops) sh ∧
    HeightsAt d.dmem sh.buf.ptr (sufB m0 ops).length 0

/-- `operands`' forms and the suffix. -/
def XO (m0 : MachineData) (ops : List FormRs) (so sh : FormsShape) (d : MachineData) : Prop :=
  FormSliceAt d.dmem so.buf.ptr ops so.forms ∧ XS m0 ops sh d

omit [Host] in
/-- The suffix carried. -/
theorem XS.move {sh : FormsShape} {d d' : MachineData} (h : XS m0 ops sh d) {L : List (BitVec 64 × Nat)}
    (hag : Agree d.dmem d'.dmem L) (hL : ∀ x ∈ sh.blocks, x ∈ L)
    (hs : Same d.dmem d'.dmem (frB 304 m0 + BitVec.ofNat 64 136) (frB 304 m0 + BitVec.ofNat 64 136) 24) :
    XS m0 ops sh d' :=
  ⟨h.1.move hs (hag.mono hL), Tables.HeightsAt.move_forms h.1 (hag.mono hL) h.2⟩

omit [Host] in
/-- The frame's 24 bytes at 136 across a call. -/
theorem same136 {d d' : DataMem} (h : Same d d' (frB 304 m0) (frB 304 m0) (304 + 8)) :
    Same d d' (frB 304 m0 + BitVec.ofNat 64 136) (frB 304 m0 + BitVec.ofNat 64 136) 24 := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

omit [Host] in
/-- A nonempty vector's buffer is its block. -/
theorem buf_block {d : DataMem} {a : BitVec 64} {fs : List FormRs} {s : FormsShape} (h : FormsAt d a fs s)
    (hne : fs ≠ []) : s.buf.block 24 = [(s.buf.ptr, 24 * s.buf.cap)] ∧ 24 * fs.length ≤ 24 * s.buf.cap ∧
      s.buf.cap ≠ 0 := by
  have h1 : fs.length ≤ s.buf.cap := h.1.2.2.2.1
  have h2 : 0 < fs.length := List.length_pos_iff.mpr hne
  have h3 : s.buf.cap ≠ 0 := by omega
  exact ⟨by simp [Buf.block, h3], by omega, h3⟩

/-- `operands`' forms and the suffix carried. -/
theorem XO.move (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {sh : FormsShape} {d d' : MachineData}
    (hX : XO m0 ops so sh d) (hag : Agree d.dmem d'.dmem (so.blocks ++ sh.blocks))
    (hs : Same d.dmem d'.dmem (frB 304 m0 + BitVec.ofNat 64 136) (frB 304 m0 + BitVec.ofNat 64 136) 24) :
    XO m0 ops so sh d' := by
  obtain ⟨hb, hle, -⟩ := buf_block h.2.2.1 h.2.2.2.1
  refine ⟨slice_move hX.1 hag (n := 24 * so.buf.cap) ?_ hle fun x hx => ?_, hX.2.move hag
    (fun x hx => List.mem_append_right _ hx) hs⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (by rw [hb]; exact List.mem_singleton_self _))
  · exact List.mem_append_left _ (List.mem_append_right _ hx)

/-- The leaf before a drop leaves the suffix's header alone. -/
theorem leaf136 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ m0 c P g st) (hstd : RegsOk 304 7 σ S m0 c g) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy d1) (hun : ([(136, 24)].all fun q => untouched Sy 0 q.1 q.2) = true) :
    Same st.data.dmem d1.dmem (frB 304 m0 + BitVec.ofNat 64 136) (frB 304 m0 + BitVec.ofNat 64 136) 24 :=
  have _ := hA
  untouched_same hm (hstd.frame' (k := k) (d := st.data)) (by decide)
    (List.all_eq_true.mp hun (136, 24) (List.mem_singleton_self _))

/-- **At `c1`, `operands`' blocks given to the runtime**: the method owns the first vector's blocks, `operands`' and the
suffix's. -/
theorem c1_own (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 304 S σ0 m0 c1 (Held rt σ0 m0 304 (PO m0) (r2 m0 ops) []) g st) :
    ∃ p1 t1 sh, AtF k 304 S (σC σ0 so) m0 c1 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      ([t1].flatMap formBlocks ++ ([(p1, 24)] ++ (so.blocks ++ sh.blocks)))
      fun d => FormSliceAt d.dmem p1 [cstB m0] [t1] ∧ XO m0 ops so sh d) g st := by
  have hC := ctxB h hS
  have hstdC := regsC h hS hA (by decide)
  have hb0 := hstdC.frame' (k := k) (d := st.data)
  obtain ⟨hdf, ⟨h31, h32, h33⟩, -, σ, s, hrt, hperm, hnb, hat⟩ := hA.p
  obtain ⟨sa, sh, hsv⟩ : ∃ sa sh, s.vecs = [sa, sh] := by
    have hvl : s.vecs.length = 2 := hat.1.2.1
    match hv : s.vecs, hvl with
    | [sa, sh], _ => exact ⟨sa, sh, rfl⟩
  have hst : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hsf : s.forms = [] := List.length_eq_zero_iff.mp hat.2.2.2.1
  have hva := hat.1.2.2 0 (by simp) (by rw [hsv]; simp)
  have hvh := hat.1.2.2 1 (by simp) (by rw [hsv]; simp)
  simp only [hsv, List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ] at hva hvh
  have hblk : ([] : List (BitVec 64 × Nat)) ++ s.blocks (r2 m0 ops) = sa.blocks ++ sh.blocks := by
    simp [GShape.blocks, Tables.tabsBlocks, hst, hsv, hsf]
  rw [hblk] at hperm hnb
  -- the first vector: one form, a buffer of 24 bytes at the ghost 43
  obtain ⟨t1, ht1⟩ : ∃ t1, sa.forms = [t1] := List.length_eq_one_iff.mp hva.1.2.1
  have hcap : sa.buf.cap = 1 := by
    have h1 := cut_usize hA (r := 0) (o := 40) (v := .lit 1) (by decide) hb0
    exact (Tables.UsizeAt.unique hva.1.1.1 h1).trans rfl
  have hsab : sa.blocks = [(sa.buf.ptr, 24)] ++ formBlocks t1 := by
    simp [FormsShape.blocks, Buf.block, hcap, ht1]
  have h43 : g 43 = sa.buf.ptr := by
    have h1 := cut_usize hA (r := 0) (o := 48) (v := .var 43) (by decide) hb0
    have h2 := hva.1.1.2.1
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h2
    exact BitVec.eq_of_toNat_eq (Tables.UsizeAt.unique h1 h2)
  obtain ⟨e31, e32, e33⟩ := ops_words h
  -- `operands` as at the entry
  have hkm : ∀ p, Mine [] σ0 S m0 p → st.data.dmem.get? p = m0.dmem.get? p := fun p hp =>
    mine_kept hC hA (by decide) hp
  have hago : Agree m0.dmem st.data.dmem so.blocks := fun p ⟨x, hx, hin⟩ =>
    hkm p (labOk_byte hC (opsBlk h hx).2 hin)
  have hfo : FormsAt st.data.dmem (reg m0 .r8) ops so :=
    h.2.2.1.move (fun i hi => hkm _ (labOk_byte hC (hdr_ok h) (inRange_add hi))) hago
  refine ⟨sa.buf.ptr, t1, sh, at_give (N := 7) (ctxC h hS) (by decide) rfl hA hstdC ⟨hdf, ⟨h43, h31.trans e31,
    h32.trans e32, h33.trans e33⟩, σ, rtOk_give hrt, ?_, fun x hx => ?_, ⟨rfl, fun i hi hi' => ?_⟩, ⟨hfo.2.1, hfo.2.2⟩,
    hvh.1, hvh.2 (by simp)⟩⟩
  · have h2 : σ0.live.Perm (so.blocks ++ (σC σ0 so).live) :=
      give_live (σ0 := σ0) (count_le_of_apart (ops_pw h) (blocks_pos so) fun x hx => (opsBlk h hx).1)
    refine List.perm_iff_count.mpr fun b => ?_
    have h1 := hperm.count_eq b
    have h2 := h2.count_eq b
    rw [hsab] at h1
    simp only [List.count_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2 ⊢
    omega
  · have new : x ∈ sa.blocks ++ sh.blocks → NewBlk (σC σ0 so) m0 σ st.data x.1 x.2 := fun hx => by
      obtain ⟨h1, h2, h3⟩ := hnb x hx
      exact ⟨h1, h2, fun i hi => ⟨(h3 i hi).1.imp_left .inl, (h3 i hi).2⟩⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · exact new (List.mem_append_left _ (by rw [hsab]; exact List.mem_append_right _ hx))
    · exact new (List.mem_append_left _ (by rw [hsab]; exact List.mem_append_left _ hx))
    · have hl : x ∈ σ.live := hperm.mem_iff.mpr (List.mem_append_right _ (opsBlk h hx).1)
      exact ⟨(hrt.rtAt.2.1.2.2 x hl).1, (hrt.rtAt.2.1.2.2 x hl).2.1, fun i hi =>
        ⟨.inl (.inr ⟨x, hx, inRange_add hi⟩), hrt.rtAt.2.1.1 x hl i hi⟩⟩
    · exact new (List.mem_append_right _ hx)
  · obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
    have := hva.1.2.2 0 (by simp) (by rw [ht1]; simp)
    simpa only [ht1, List.getElem_cons_zero] using this

/-! ## The drops -/

/-- **The drop of `[constant(gpow(opcode))]`**, from `c1` to `c2`. -/
theorem c1_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {p1 : BitVec 64} {t1 : Option Node} {sh : FormsShape}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 c1 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      ([t1].flatMap formBlocks ++ ([(p1, 24)] ++ (so.blocks ++ sh.blocks)))
      fun d => FormSliceAt d.dmem p1 [cstB m0] [t1] ∧ XO m0 ops so sh d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 c2 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      ([(p1, 24)] ++ (so.blocks ++ sh.blocks)) (XO m0 ops so sh)) g' st') st := by
  have hS : 304 ≤ S := by omega
  have hstd := regsC h hS hA (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := c1_regs
  refine own_drop (N := 7) (q := 7) (A := c1) (B := c2) (fs := [cstB m0]) (ns := [t1]) (Xr := XO m0 ops so sh) hdrop
    (ctxC h hS) hSr (by decide) rfl
    (by decide) rfl rfl hA hstd hm hpc c1_call (by decide +kernel) hr1 (.refl _) (by simp)
    (.inr ⟨(p1, 24), by simp, rfl, by simp⟩) ((hm.regs .rdi _ hr2).trans hA.p.2.1.1)
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]; rfl) (fun hX hag => ⟨?_, ?_⟩)
    fun d2 hX hag hfr => hX.move h (hag.mono fun x hx => List.mem_append_right _ hx) (same136 hfr)
  · exact slice_move hX.1 hag (n := 24) (by simp) (by simp) fun x hx => List.mem_append_left _ hx
  · exact hX.2.move h (hag.mono fun x hx => List.mem_append_right _ (List.mem_append_right _ hx))
      (leaf136 hA hstd hm c1_writes)

/-- **The free of its buffer**, from `c2` to `c3`. -/
theorem c2_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {p1 : BitVec 64} {sh : FormsShape}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 c2 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      ([(p1, 24)] ++ (so.blocks ++ sh.blocks)) (XO m0 ops so sh)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 c3 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      (so.blocks ++ sh.blocks) (XO m0 ops so sh)) g' st') st := by
  have hS : 304 ≤ S := by omega
  have hstd := regsC h hS hA (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c2_regs
  exact own_free (N := 7) (q := 7) (A := c2) (B := c3) (Xr := XO m0 ops so sh) hfree (ctxC h hS) hSr (by decide) rfl
    (by decide) rfl rfl hA hstd hm hpc c2_call (by decide +kernel) hr1 (.refl _)
    ((hm.regs .rdi _ hr2).trans hA.p.2.1.1)
    (fun hX hag => hX.move h (hag.mono fun x hx => List.mem_append_right _ hx) (leaf136 hA hstd hm c2_writes))
    fun d2 hX hag hfr => hX.move h hag (same136 hfr)

/-- **The drop of `operands`**, from `c3` to `c4`. -/
theorem c3_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {p1 : BitVec 64} {sh : FormsShape}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 c3 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      (so.blocks ++ sh.blocks) (XO m0 ops so sh)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 c4 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      ([(so.buf.ptr, 24 * so.buf.cap)] ++ sh.blocks) (XS m0 ops sh)) g' st') st := by
  have hS : 304 ≤ S := by omega
  have hstd := regsC h hS hA (by decide)
  obtain ⟨hb, hle, -⟩ := buf_block h.2.2.1 h.2.2.2.1
  obtain ⟨-, -, h32, h33⟩ := hA.p.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := c3_regs
  refine own_drop (N := 7) (q := 7) (A := c3) (B := c4) (fs := ops) (ns := so.forms) (Xr := XS m0 ops sh) hdrop
    (ctxC h hS) hSr (by decide) rfl (by decide) rfl rfl hA hstd hm hpc c3_call (by decide +kernel) hr1 ?_
    (List.length_pos_iff.mpr h.2.2.2.1) (.inr ⟨(so.buf.ptr, 24 * so.buf.cap), by simp, rfl, hle⟩)
    ((hm.regs .rdi _ hr2).trans h32) ?_ (fun hX hag => ?_)
    fun d2 hX hag hfr => hX.move hag (fun x hx => List.mem_append_right _ hx) (same136 hfr)
  · rw [FormsShape.blocks, hb]
    refine List.perm_iff_count.mpr fun b => ?_
    simp only [List.count_append]
    omega
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 33).toNat = _
    rw [h33, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h.2.2.1.1.2.2.1.1
  · exact hX.move h hag (leaf136 hA hstd hm c3_writes)

/-- **The free of `operands`' buffer**, from `c4` to `d0`: its capacity is not zero, `operands` being nonempty. -/
theorem c4_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {p1 : BitVec 64} {sh : FormsShape}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 c4 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      ([(so.buf.ptr, 24 * so.buf.cap)] ++ sh.blocks) (XS m0 ops sh)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 d0 (Own rt (σC σ0 so) m0 (PC p1 ops so)
      sh.blocks (XS m0 ops sh)) g' st') st := by
  have hS : 304 ≤ S := by omega
  have hstd := regsC h hS hA (by decide)
  obtain ⟨-, -, hc0⟩ := buf_block h.2.2.1 h.2.2.2.1
  obtain ⟨-, h31, h32, -⟩ := hA.p.2.1
  have h63 : so.buf.cap < 2 ^ 63 := h.2.2.1.1.2.2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC4 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · refine absurd ?_ hc0
    have h1 : CmpOp.apply .eq .W64 (g 31) (BitVec.ofNat 64 0) = true := hc.1
    rw [eq64, beq_iff_eq, h31] at h1
    have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · obtain ⟨hr1, hr2⟩ := c4_regs
    exact own_free (N := 7) (q := 7) (A := c4) (B := d0) (x := (so.buf.ptr, 24 * so.buf.cap)) (Xr := XS m0 ops sh) hfree
      (ctxC h hS) hSr (by decide) rfl (by decide) rfl rfl hA hstd hm hpc c4_call (by decide +kernel) hr1 (.refl _)
      ((hm.regs .rdi _ hr2).trans h32)
      (fun hX hag => hX.move hag (fun x hx => List.mem_append_right _ hx) (leaf136 hA hstd hm c4_writes))
      fun d2 hX hag hfr => hX.move hag (fun x hx => hx) (same136 hfr)

/-- The records from `d0` on: the suffix. -/
abbrev r3 (m0 : MachineData) (ops : List FormRs) (fs : List (Nat × FormRs)) (vs : List (Nat × List FormRs) := []) :
    GRecs := rB fs ([(136, sufB m0 ops)] ++ vs)

/-- **At `d0`, the suffix the only record.** -/
theorem d0_held {p1 : BitVec 64} {sh : FormsShape} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 d0 (Own rt (σC σ0 so) m0 (PC p1 ops so) sh.blocks (XS m0 ops sh)) g st) :
    AtF k 304 S (σC σ0 so) m0 d0 (Held rt (σC σ0 so) m0 304 (fun _ => True) (r3 m0 ops []) []) g st := by
  obtain ⟨hdf, -, σ, hrt, hperm, hnb, hX⟩ := hA.p
  have hblk : ([] : List (BitVec 64 × Nat)) ++ GShape.blocks (r3 m0 ops []) { sh0 with vecs := [sh] } = sh.blocks := by
    simp [GShape.blocks, Tables.tabsBlocks]
  refine hA.reP ⟨hdf, trivial, nofun, σ, { sh0 with vecs := [sh] }, hrt, by rw [hblk]; exact hperm,
    by rw [hblk]; exact hnb, ⟨⟨rfl, fun i hi => by simp at hi⟩, rfl, fun i hi hi' => ?_⟩, fun h => by simp at h,
    fun f hf => by simp at hf, rfl, fun i hi => by simp at hi⟩
  obtain rfl : i = 0 := by
    have : i < 1 := hi
    omega
  exact ⟨hX.1, fun _ => hX.2⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
