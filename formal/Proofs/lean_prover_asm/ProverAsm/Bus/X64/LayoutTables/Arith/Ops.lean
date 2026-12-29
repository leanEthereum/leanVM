module

public import ProverAsm.Bus.X64.LayoutTables.Arith.SD
public import ProverAsm.Bus.X64.LayoutTables.Recs.Rows
public import ProverAsm.Bus.X64.LayoutTables.Recs.Vec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `flushes_arith`: the operands and the `Flushes` builders

A `constant(E::ZERO)` built inline made a record (`a_const`); what a `Flushes` builder (`bytecode`, `memory_cols`,
`memory`) is given at a callee entered at the frame's base (`flushesArgsA`); the call `bytecode` (`a_bytecode`:
`Recs.held_rows`, the call taking the `Flushes`' buffers and the operands' blocks).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP formWr constW hasWord wroteLen
  inline_const constNode_blocks vD live_pairwise rowsBlocks)

set_option Elab.async false

@[expose] public section

theorem square_pos : ∀ t ∈ squareRodata, 0 < t.2.length := by decide

theorem flushesRodata_pos : ∀ t ∈ flushesRodata, 0 < t.2.length := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {mul : Bool} {m0 d1 : MachineData}

/-- **`.LCPI1191_0` 32-byte aligned** (`lcpiAligned`) at a cut `c'` with the ghosts of a cut `c`, both `Std`. -/
theorem lcpi_ok (h : FlushesArithPre rt S σ0 mul m0) {c c' : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtA k S σ0 m0 c P g st) (hc : Std c = true)
    (hc' : Std c' = true) {d : MachineData} : ∀ q ∈ lcpiAligned, (q.1.eval (c'.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [lcpiAligned, List.mem_singleton] at hq
  subst hq
  have h21 := base_lab hA hc (j := 3) (by decide)
  have hal := (tab_ok h (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.2
  have hb : (c'.envAt k g d).base 4 = g 21 := by
    apply Env.base_eq (n := 32)
    show (c'.regions g)[4]? = _
    rw [region_get hc' (by decide)]
    rfl
  show (BinOp.apply .and .W64 ((c'.envAt k g d).base 4 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [Tables.and31_toNat, hb, h21, BitVec.ofInt_ofNat, BitVec.add_zero]
  have : Statement.tableAlign lcpi = 32 := by decide
  rw [this] at hal
  exact Nat.lt_one_iff.mpr hal

/-- **A `constant(E::ZERO)` built inline made a record**, from a cut `A` to `B`: the leaf writes the form at the
frame's `o` and its leaf in region `rl` (a block the code is filling); the edge drops it, now the record's. -/
theorem a_const (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {A B : Cut2} (hAs : Std A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r pad) g st) (hbl : BlkIn 9 A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 9 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B 9) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 688 r)
    {o rl : Nat} {bl : BitVec 64} (ho : o + 24 ≤ 696) (hblr : (A.regions g)[rl]? = some (bl, 544))
    (hwr : (formWr 0 o rl ++ constW rl).all (hasWord A Sy) = true) (hlen : wroteLen Sy rl = true)
    (hp : pad.Perm ([(bl, 544)] ++ pad0)) (hz : o ∈ r.hz → False := by decide) :
    AtA k S σ0 m0 B (Held rt σ0 m0 688 P { r with fs := r.fs ++ [(o, constant 0)] } pad0) g st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hform := inline_const hA hm hb0 (o := o) (by omega) hblr hwr hlen
  have hF2 := hF.addForm (o := o) (by rw [constNode_blocks]; exact hp) hform (fun h' => (hz h').elim)
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF2

/-- **What a `Flushes` builder is given** at a callee entered at the frame's base: the `Flushes` (the frame's 48
bytes at `fo`) its first argument, the frame's ranges `ws` and the blocks `bl` of the forms passed. -/
theorem flushesArgsA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {ws : List (Nat × Nat)}
    (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {fo : Nat} {f : FlushesRs} {sh : FlushesShape} (hfl : FlushesAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 fo) f sh)
    (hcap : FlCap sh) {bl : List (BitVec 64 × Nat)}
    (hbl : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hpos : ∀ x ∈ bl, 0 < x.2)
    (hbp : (sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    EntryOk rt Sr σ d1 ∧
      SelfAt σ d1.dmem (frB 688 m0 + BitVec.ofNat 64 fo) sh.push.buf sh.pull.buf f.push.length f.pull.length ∧
      ArgsOk σ Sr sh.push.buf sh.pull.buf (frameAreas 688 m0 ws) bl d1 ∧
      FlushesConstsAt σ Sr (frameAreas 688 m0 ws ++ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl) d1 := by
  have hpos' : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl, 0 < x.2 := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      exacts [Tables.Buf.block_pos (by decide) hx, Tables.Buf.block_pos (by decide) hx]
    · exact hpos x hx
  have hnb : ∀ x ∈ sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧
      0 < x.2 := fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos' x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ 696 := fun w hw' => ⟨(hw w hw').2.2, (hw w hw').2.1⟩
  obtain ⟨hR, h16, hret⟩ := frame_callee h hC hSr hrsp hk0 hrt
  have hc := constsA h hC hSr hrsp hrt hkm hws (bl := sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl)
    fun x hx => (hnb x hx).2
  refine ⟨⟨hR, hdf, h16, hret⟩, ⟨hfl.1.1, hfl.2.1, hcap.1, hcap.2, fun x hx => hA3 x (List.mem_append_left _ hx)⟩,
    ⟨hA1, hA2, fun x hx => hA3 x (List.mem_append_right _ hx), hA4⟩,
    by simpa only [List.append_assoc] using hc, fun ts hts => ?_⟩
  have hp : ∀ t ∈ ts, 0 < t.2.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl
    exacts [clmul_pos, square_pos, sdRodata_pos, flushesRodata_pos]
  obtain ⟨hT, hTa, hTo⟩ := tablesA h hC hSr hrsp hrt hkm hts hp hws
    (bl := sh.push.buf.block 24 ++ sh.pull.buf.block 24 ++ bl) fun x hx => (hnb x hx).2
  exact ⟨hT, fun b hb => hTa b (by simpa only [List.append_assoc] using hb), hTo⟩

/-- **`bytecode(pc, cnt, op, operands)`**, from a cut `A` to `B` (no block being filled): the records `r0` (the
`Flushes` `f` at `fo`, no vector) and the operands' vector at the frame's `oV`, its forms of height `0`; `bytecode`
pushes its row to the `Flushes` and frees the operands, the other records kept. -/
theorem a_bytecode (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 688 A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop}
    {r0 : GRecs} {f : FlushesRs} (hfl0 : r0.fl = some f) (hvs0 : r0.vs = []) {oV pc cnt op : Nat}
    {ops : List FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } []) g st)
    (hbl : BlkIn 9 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call bytecodeLabel B.i))
    (hw : ∀ w ∈ [(r0.fo, 48), (oV, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oV, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(r0.fo, 48), (oV, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hwo : WriteOk 9 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(r0.fo, 48), (oV, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hr8 : Sy.reg .r8 = some (.ptr 0 oV)) (hrsi : (reg st1.data .rsi).toNat = pc)
    (hrdx : (reg st1.data .rdx).toNat = cnt) (hrcx : (reg st1.data .rcx).toNat = op)
    (hun : (({ r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } : GRecs).recs.all
      fun q => untouched Sy 0 q.1 q.2) = true)
    (hrecA : RecsIn 688 { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] }) (hne : ∀ f ∈ ops, f.terms ≠ [])
        (hops : ops ≠ [])
    (hrec : ∀ q ∈ ({ r0 with fl := none } : GRecs).recs, ∀ w ∈ [(r0.fo, 48), (oV, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : RecsIn 688 { r0 with fl := none })
    (hP : ∀ d2, P (gC [] [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtA k S σ0 m0 B
      (Held rt σ0 m0 688 P { r0 with fl := some (f.bytecode pc cnt op ops) } []) g' st2) st1 := by
  have hS : 688 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  have hF := Held.leaf hC hA hA.p hstd hbl hm hwi hwo hun hrecA
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 688 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi _ hrdi
  have hr81 := hreg .r8 oV hr8
  -- the records' shape: one vector
  have hshape : ∀ s, GAt { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } st1.data.dmem (frB 688 m0) s →
      ∃ v0, s.vecs = [v0] ∧ s.vecs.getD 0 vD = v0 := fun s hat => by
    obtain ⟨v0, hv0⟩ := List.length_eq_one_iff.mp hat.1.2.1
    exact ⟨v0, hv0, by rw [hv0]; rfl⟩
  refine Eventually.mono (held_rows (S' := bytecodeStack Sr 0) (l := bytecodeLabel)
    (Pc := fun σ s => BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length ops (s.vecs.getD 0 vD))
    (Qc := fun σ s => BytecodePost rt (bytecodeStack Sr 0) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length ops (s.vecs.getD 0 vD))
    (r := { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] })
    (rk := { r0 with fl := none }) (push := (rowOf (({} : FlushesRs).bytecode pc cnt op ops)).1)
    (pull := (rowOf (({} : FlushesRs).bytecode pc cnt op ops)).2)
    (X := fun s => (s.vecs.getD 0 vD).blocks) (sk := fun s => { s with vecs := [] }) (ws := [(oV, 24)])
    (fun σ s => hbc _ σ _ _ _ _ _ _ le_rfl) hC hSr hBl hBal hfl0 rfl rfl hA hstd hm hpc hF
    (fun s hat => ?_) (fun s _ => blkIn_mono hbl fun x hx => nomatch hx) (fun w hw' => (hw w hw').2.1) hok hcv
    hrsp hrec hrec2 (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_)
    (fun σ s d2 hq => ?_) hP) fun _ h => h
  · -- the records the call keeps
    obtain ⟨v0, hv0, hge⟩ := hshape s hat
    obtain ⟨⟨ht, -, -⟩, hcol, -, hl, hfs⟩ := hat
    refine ⟨⟨⟨ht, by simp [hvs0], fun i h => absurd h (by simp [hvs0])⟩, hcol, fun _ h => by simp at h, hl,
      fun i h h' => ⟨(hfs i h h').1, fun hz => (hfs i h h').2 (List.mem_append_left _ hz)⟩⟩,
      List.perm_iff_count.mpr fun a => ?_⟩
    rw [hge]
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hfl0, List.count_append]
    omega
  · -- `bytecode`'s precondition
    obtain ⟨v0, hv0, hge⟩ := hshape s hat
    obtain ⟨⟨-, -, hvs⟩, -, hfl, -, -⟩ := hat
    obtain ⟨hfl, hcap⟩ := hfl f hfl0
    have hfv : FormsAt st1.data.dmem (off (frB 688 m0) oV) ops v0 ∧
        HeightsAt st1.data.dmem v0.buf.ptr ops.length 0 := by
      have := hvs 0 (by simp) (by simp [hv0])
      simp only [hv0, List.getElem_cons_zero] at this
      exact ⟨this.1, this.2 (by simp)⟩
    obtain ⟨hfv, hH⟩ := hfv
    -- the blocks the call takes: the `Flushes`' buffers and the operands'
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ v0.blocks
    let rest := rowsBlocks s.fl ++ GShape.blocks { r0 with fl := none } { s with vecs := [] }
    have hL : ([] ++ s.blocks { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] }).Perm (bl ++ rest) :=
      List.perm_iff_count.mpr fun a => by
        simp [bl, rest, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hfl0, List.count_append]
        omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ s.blocks { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => Tables.apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgsA h hC hSr hrt hrsp hk0 hkm hdf
      (ws := [(r0.fo, 48), (oV, 24)]) hw hwp hfl hcap (bl := v0.blocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => Tables.FormsShape.blocks_pos hx) hbp
    show BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length ops
      (s.vecs.getD 0 vD) st1.data
    rw [hge]
    unfold BytecodePre
    rw [hrdi1, hr81]
    exact ⟨hE, hSelf, hfv, hops, hne, hH, hArgs, hCon⟩
  · -- `bytecode`'s postcondition, its row
    simp only [BytecodePost, hrsi, hrdx, hrcx, hrdi1] at hq
    exact hq

/-- **`memory_cols(address, cnt, columns)`**, from a cut `A` to `B` (no block being filled): the records `r0` (the
`Flushes` `f` at the frame's `r0.fo`), the forms `fs0`, then the address `fA` at the frame's `oa` (height `0`), the
columns `cs` at the frame's `oc` (read, not written): `f` with the row `memory_cols` appends, the address freed
(`held_rows`); the ghosts' facts `P` becoming `Q`. -/
theorem a_memCols (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 688 A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = []) {P Q : (Nat → BitVec 64) → Prop}
    {r0 : GRecs} {f : FlushesRs} (hfl0 : r0.fl = some f) {fs0 : List (Nat × FormRs)} {fA : FormRs}
    {oa oc cnt : Nat} {cs : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P { r0 with fs := fs0 ++ [(oa, fA)] } []) g st)
    (hbl : BlkIn 9 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call memoryColsLabel B.i))
    (hw : ∀ w ∈ [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hwo : WriteOk 9 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(r0.fo, 48), (oa, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] []) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hrsi : Sy.reg .rsi = some (.ptr 0 oa)) (hrcx : Sy.reg .rcx = some (.ptr 0 oc))
    (hrdx : (reg st1.data .rdx).toNat = cnt) (hr8 : (reg st1.data .r8).toNat = cs.length)
    (hv : NatsAt st1.data.dmem (off (frB 688 m0) oc) cs) (hH : UsizeAt st1.data.dmem (off (frB 688 m0) (oa + 8)) 0)
    (hun : (({ r0 with fs := fs0 ++ [(oa, fA)] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrecA : RecsIn 688 { r0 with fs := fs0 ++ [(oa, fA)] })
    (hrec : ∀ q ∈ ({ r0 with fl := none, fs := fs0 } : GRecs).recs,
      ∀ w ∈ [(r0.fo, 48), (oa, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : RecsIn 688 { r0 with fl := none, fs := fs0 })
    (hQ : ∀ d2, Q (gC [] [] [] (A.envAt k g st.data) d2))
    (hlen : 0 < cs.length ∧ cs.length ≤ 3 := by decide +kernel) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtA k S σ0 m0 B
      (Held rt σ0 m0 688 Q { r0 with fl := some (f.memoryCols fA cnt cs), fs := fs0 } []) g' st2) st1 := by
  have hS : 688 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  have hF := Held.leaf hC hA hA.p hstd hbl hm hwi hwo hun hrecA
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 688 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi _ hrdi
  have hrsi1 := hreg .rsi oa hrsi
  have hrcx1 := hreg .rcx oc hrcx
  -- the records' shape: the address last
  have hsplit : ∀ s, GAt { r0 with fs := fs0 ++ [(oa, fA)] } st1.data.dmem (frB 688 m0) s →
      GAt { r0 with fs := fs0 } st1.data.dmem (frB 688 m0) { s with forms := s.forms.take fs0.length } ∧
        FormAt st1.data.dmem (off (frB 688 m0) oa) fA ((s.forms.drop fs0.length).headD none) ∧
        s.blocks { r0 with fs := fs0 ++ [(oa, fA)] } = GShape.blocks { r0 with fs := fs0 }
          { s with forms := s.forms.take fs0.length } ++ formBlocks ((s.forms.drop fs0.length).headD none) :=
    fun s hat => by
      obtain ⟨hat0, hl, hts, hbs⟩ := Tables.GAt.split (rk := { r0 with fs := fs0 }) hat
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
      have := hts 0 (by simp) (by simp [ht])
      simp only [ht] at this hbs ⊢
      exact ⟨hat0, this, by simpa using hbs⟩
  have hkeep : ∀ s, GAt { r0 with fs := fs0 } st1.data.dmem (frB 688 m0) s →
      GAt { r0 with fl := none, fs := fs0 } st1.data.dmem (frB 688 m0) s := fun s h =>
    ⟨h.1, h.2.1, fun _ h => by simp at h, h.2.2.2⟩
  refine held_rows (S' := memoryColsStack Sr 0) (l := memoryColsLabel)
    (Pc := fun σ s => MemoryColsPre rt (memoryColsStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop fs0.length).headD none) cs)
    (Qc := fun σ s => MemoryColsPost rt (memoryColsStack Sr 0) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length fA ((s.forms.drop fs0.length).headD none) cs)
    (r := { r0 with fs := fs0 ++ [(oa, fA)] })
    (rk := { r0 with fl := none, fs := fs0 }) (push := (rowOf (({} : FlushesRs).memoryCols fA cnt cs)).1)
    (pull := (rowOf (({} : FlushesRs).memoryCols fA cnt cs)).2)
    (X := fun s => formBlocks ((s.forms.drop fs0.length).headD none))
    (sk := fun s => { s with forms := s.forms.take fs0.length }) (ws := [(oa, 24)])
    (fun σ s => hmc _ 0 σ _ _ _ _ _ _ _ le_rfl) hC hSr hBl hBal hfl0 rfl rfl hA hstd hm hpc hF
    (fun s hat => ?_) (fun s _ => blkIn_mono hbl fun x hx => nomatch hx)
    (fun w hw' => (hw w (by simp only [List.mem_cons] at hw' ⊢; tauto)).2.1) hok hcv
    hrsp hrec hrec2 (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun σ s d2 hq => ?_) hQ
  · -- the records the call keeps
    obtain ⟨hat0, -, hbs⟩ := hsplit s hat
    refine ⟨hkeep _ hat0, ?_⟩
    rw [hbs]
    refine List.perm_iff_count.mpr fun a => ?_
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
    omega
  · -- `memory_cols`' precondition
    obtain ⟨hat0, hfA, hbs⟩ := hsplit s hat
    obtain ⟨hfl, hcap⟩ := hat.2.2.1 f hfl0
    let tA := (s.forms.drop fs0.length).headD none
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ formBlocks tA
    let rest := rowsBlocks s.fl ++
      GShape.blocks { r0 with fl := none, fs := fs0 } { s with forms := s.forms.take fs0.length }
    have hL : ([] ++ s.blocks { r0 with fs := fs0 ++ [(oa, fA)] }).Perm (bl ++ rest) := by
      rw [List.nil_append, hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp [bl, rest, tA, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hfl0, List.count_append]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ s.blocks { r0 with fs := fs0 ++ [(oa, fA)] } :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => Tables.apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgsA h hC hSr hrt hrsp1 hk0 hkm hdf
      (ws := [(r0.fo, 48), (oa, 24), (oc, 8 * cs.length)]) hw hwp hfl hcap (bl := formBlocks tA)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => Tables.formBlocks_pos hx) hbp
    show MemoryColsPre rt (memoryColsStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length fA tA
      cs st1.data
    unfold MemoryColsPre
    rw [hrdi1, hrsi1, hrcx1]
    refine ⟨hE, hSelf, hfA, fun i hi => ⟨0, ?_, le_refl _⟩, hv, hr8, hlen.1, hlen.2, hArgs,
      hCon.sub fun r hr => List.mem_append_left _ hr⟩
    obtain rfl : i = 0 := by omega
    rw [Term.off_add]
    exact hH
  · -- `memory_cols`' postcondition, its row
    simp only [MemoryColsPost, hrdx, hrdi1] at hq
    exact hq

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
