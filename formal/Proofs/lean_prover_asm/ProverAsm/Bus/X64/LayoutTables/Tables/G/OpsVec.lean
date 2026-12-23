module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `tables`' phases G and F: an operands' vector built by a leaf

`bytecode`'s operands are built into a buffer the code is filling: each operand but the last a form on the frame,
the last one written into the buffer inline. A leaf then copies the frame's forms into the buffer and writes the
vector's header on the frame (`GFacts.opsVec`): the forms and the buffer become one `Vec<Form>` record, its forms of
height `0`. The frame's forms may be overwritten after their copy (F's header overwrites one), so their bytes are
read at the cut (`cut_usize`, `FormAt.copyTo`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- **G's last forms split off its records**: the records before, the forms `ts` of `ops`, the blocks; the other
records' shapes unchanged. -/
theorem GAt.split {rk : GRecs} {ops : List (Nat × FormRs)} {d : DataMem} {fr : BitVec 64} {s : GShape}
    (h : GAt { rk with fs := rk.fs ++ ops } d fr s) :
    ∃ s0, ∃ ts : List (Option Node), GAt rk d fr s0 ∧ ts.length = ops.length ∧
      (∀ i (h : i < ops.length) (h' : i < ts.length), FormAt d (off fr ops[i].1) ops[i].2 ts[i]) ∧
      GShape.blocks { rk with fs := rk.fs ++ ops } s = GShape.blocks rk s0 ++ ts.flatMap formBlocks := by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  simp only [List.length_append] at hl hfs
  refine ⟨⟨t, cols, names, fl, forms.take rk.fs.length, vecs⟩, forms.drop rk.fs.length,
    ⟨ht, hc, hfl, by simp; omega, fun i hi hi' => ?_⟩, by simp; omega, fun i hi hi' => ?_, ?_⟩
  · have := hfs i (by omega) (by simp at hi'; omega)
    simp only [List.getElem_append_left hi, List.getElem_take] at this ⊢
    exact this
  · have := hfs (rk.fs.length + i) (by omega) (by simp at hi'; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
    rw [List.getElem_drop]
    exact this.1
  · simp only [GShape.blocks, List.append_assoc]
    rw [← List.flatMap_append, List.take_append_drop]

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A `usize` the cut knows**, at the cut. -/
theorem cut_usize (hA : At2 k m0 fsz Out H c P g st) {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ c.words)
    {b : BitVec 64} {n : Nat} (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) :
    UsizeAt st.data.dmem (b + BitVec.ofNat 64 o) (v.eval (c.envAt k g st.data)).toNat :=
  usizeAt_of_bytes fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := hA.m.known _ hw i hi
    rwa [Env.base_eq hb] at this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The operands a `Vec<Form>` record**, across a leaf from a cut `A` of G whose records are `r0`, the forms `fs0`
and the operands `ops` on the frame: the leaf copies each operand's root and length into the buffer (region `rb`, the
block `(gb, 24 · (m + 1))` being filled, `m` the operands' number) with height `0`, as the cut knows it, the last
operand `fl` already in the buffer (its tree's blocks being filled too), and writes the vector's header at the
frame's `oV`; the other records' frame bytes it leaves alone. The operands and the buffer become a record at `oV`,
of height `0`; the blocks still being filled are `padK`. -/
theorem GFacts.opsVec (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {A : Cut2} (hA0 : Std0 A = true)
    {n : Nat} {r0 : GRecs} {fs0 ops : List (Nat × FormRs)} {pad padK : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (GFacts rt σ0 m0 n { r0 with fs := fs0 ++ ops } pad) g st) {Sy : SState}
    {d1 : MachineData} (hm : Match (A.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (A.envAt k g st.data) lim a →
      InLim (A.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (({ r0 with fs := fs0 } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs0 } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {rb : Nat} {gb : BitVec 64} (hb : (A.regions g)[rb]? = some (gb, 24 * (ops.length + 1)))
    {fl : FormRs} {tl : Option Node}
    (hpp : pad.Perm (padK ++ (gb, 24 * (ops.length + 1)) :: formBlocks tl)) (hpK : PadOk padK)
    (hl : FormAt d1.dmem (off gb (24 * ops.length)) fl tl)
    (hlh : UsizeAt d1.dmem (off gb (24 * ops.length + 8)) 0)
    (hcp : (List.range ops.length).all (fun i => copied Sy rb (24 * i) 0 ((ops.map Prod.fst).getD i 0) 1 &&
      copied Sy rb (24 * i + 16) 0 ((ops.map Prod.fst).getD i 0 + 16) 1 && wrote Sy rb (24 * i + 8) (.lit 0)) = true)
    (hht : ((ops.map Prod.fst).all fun o => A.words.contains ⟨0, o + 8, 8, .lit 0⟩) = true)
    (hops : ∀ q ∈ ops, q.1 + 24 ≤ 2064)
    {oV : Nat} (hoV : oV + 24 ≤ 2064)
    (hhd : ([⟨0, oV, 8, .lit (ops.length + 1)⟩, ⟨0, oV + 8, 8, .ptr rb 0⟩, ⟨0, oV + 16, 8, .lit (ops.length + 1)⟩] :
      List Write).all (hasWord A Sy) = true)
    (hz : ({ r0 with fs := fs0 } : GRecs).HzOk (r0.hz ++ [oV])) (hm63 : ops.length + 1 < 2 ^ 63) :
    GFacts rt σ0 m0 n { r0 with fs := fs0, vs := r0.vs ++ [(oV, ops.map Prod.snd ++ [fl])], hz := r0.hz ++ [oV] }
      padK g d1 := by
  have hb0 := frame_region (d := st.data) hA hA0
  set m := ops.length with hmdef
  have hgb : (A.envAt k g st.data).base rb = gb := Env.base_eq hb
  have hgb0 : gb ≠ 0 ∧ gb.toNat % 8 = 0 :=
    hA.p.2 _ (hpp.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self))
  have hcpi := List.all_eq_true.mp hcp
  have hhdw := List.all_eq_true.mp hhd
  -- the header
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval (A.envAt k g st.data)).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have e0 := usize_has hA hm (hhdw ⟨0, oV, 8, .lit (m + 1)⟩ (by simp)) hb0 (by show oV + 8 ≤ 2072; omega)
  have e8 := usize_has hA hm (hhdw ⟨0, oV + 8, 8, .ptr rb 0⟩ (by simp)) hb0 (by show oV + 8 + 8 ≤ 2072; omega)
  have e16 := usize_has hA hm (hhdw ⟨0, oV + 16, 8, .lit (m + 1)⟩ (by simp)) hb0
    (by show oV + 16 + 8 ≤ 2072; omega)
  rw [hlit _ (by omega)] at e0 e16
  rw [show (Sym.ptr rb 0).eval (A.envAt k g st.data) = gb by
    show (A.envAt k g st.data).base rb + BitVec.ofInt 64 0 = _
    rw [hgb]
    exact BitVec.add_zero _] at e8
  have hhdr : VecHdrAt d1.dmem (off (fr0 m0) oV) ⟨m + 1, gb⟩ (m + 1) :=
    Term.vecHdrAt_words (b := ⟨m + 1, gb⟩) e0 e8 e16 (le_refl _) hm63 hgb0.1 hgb0.2
  -- each copy's height `0`
  have hht' : ∀ i, i < m → UsizeAt d1.dmem (off gb (24 * i + 8)) 0 := fun i hi => by
    have hc := hcpi i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hc
    rw [off]
    exact usize_leaf hm hb (by omega) (wrote_spec hc.2)
  refine GFacts.leafWith hpre hS hA hA0 hm hw hlim hpK rfl fun s hat hag => ?_
  obtain ⟨s0, ts, hat0, htl, hts, hbs⟩ := GAt.split (rk := { r0 with fs := fs0 }) hat
  have hag0 : Agree st.data.dmem d1.dmem (GShape.blocks { r0 with fs := fs0 } s0) :=
    hag.mono fun x hx => by rw [hbs]; exact List.mem_append_left _ hx
  have hat1 := (hat0.move hag0 fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)).setHz hz
  -- the copies
  have hcopy : ∀ i (hi : i < m) (hi' : i < ts.length),
      FormAt d1.dmem (off gb (24 * i)) ops[i].2 ts[i] := fun i hi hi' => by
    have hc := hcpi i (List.mem_range.mpr hi)
    have ho : (ops.map Prod.fst).getD i 0 = ops[i].1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    simp only [Bool.and_eq_true, ho] at hc
    obtain ⟨⟨hr, hl16⟩, -⟩ := hc
    have hq := hops _ (List.getElem_mem hi)
    have hmap : ∀ o', o' + 8 ≤ 2072 → Mapped (A.envAt k g st.data).mem0
        ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 o') (8 * 1) := fun o' ho' j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs0 := copy_same hm hb (od := 24 * i) (by omega) hr (hmap _ (by omega))
    have hs16 := copy_same hm hb (od := 24 * i + 16) (by omega) hl16 (hmap _ (by omega))
    rw [Env.base_eq hb0] at hs0 hs16
    have h8 := cut_usize hA (List.contains_iff_mem.mp (List.all_eq_true.mp hht _
      (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩))) hb0
    rw [hlit 0 (by decide)] at h8
    refine FormAt.copyTo (hts i hi hi') (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h8)
      (by rw [off, off]; exact hs0) (by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs16)
      (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, ← off]; exact hht' i hi) (hag.mono fun x hx => ?_)
    rw [hbs]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)
  -- the vector
  have hfv : FormsAt d1.dmem (off (fr0 m0) oV) (ops.map Prod.snd ++ [fl]) ⟨⟨m + 1, gb⟩, ts ++ [tl]⟩ := by
    refine ⟨by simpa using hhdr, by simp [htl], fun i hi hi' => ?_⟩
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    rcases Nat.lt_or_ge i m with h1 | h1
    · simp only [List.getElem_append_left (show i < (ops.map Prod.snd).length by simpa using h1),
        List.getElem_append_left (show i < ts.length by omega), List.getElem_map]
      exact hcopy i h1 (by omega)
    · obtain rfl : i = m := by omega
      simp only [List.getElem_append_right (show (ops.map Prod.snd).length ≤ m by simp [hmdef]),
        List.getElem_append_right (show ts.length ≤ m by omega), List.length_map, htl]
      simpa [hmdef] using hl
  have hH : HeightsAt d1.dmem gb (ops.map Prod.snd ++ [fl]).length 0 := fun i hi => ⟨0, by
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    rcases Nat.lt_or_ge i m with h1 | h1
    · exact hht' i h1
    · obtain rfl : i = m := by omega
      exact hlh, le_refl _⟩
  obtain ⟨hat2, hbs2⟩ := hat1.pushVec hfv fun _ => hH
  have h3 : GShape.blocks { r0 with fs := fs0, hz := r0.hz ++ [oV] } s0 = GShape.blocks { r0 with fs := fs0 } s0 :=
    rfl
  rw [h3] at hbs2
  refine ⟨_, hat2, ?_⟩
  rw [hbs]
  refine ((hpp.append_right _).trans ?_).trans (hbs2.symm.append_left _)
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append, List.count_cons, FormsShape.blocks, Buf.block, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_one_ne_zero, ite_false, List.count_nil]
  omega

/-- An empty `Vec<Form>`'s shape. -/
def vD : FormsShape := ⟨⟨0, 0⟩, []⟩

/-- **`bytecode(pc, cnt, op, operands)`**, from a cut `A` of G to `B`: the records `r0` (named, the `Flushes` `f` at
`fo`, no vector) and the operands' vector at the frame's `oV`, its forms of height `0`; `bytecode` pushes its row to
the `Flushes` and frees the operands, the other records kept. -/
theorem g_bytecode (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs.take 10 = rsG)
    (hBr : B.rs = A.rs.take 10) (hAl : A.labels = labsG) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r0 : GRecs} {f : FlushesRs}
    (hfl0 : r0.fl = some f) (hvs0 : r0.vs = []) {oV pc cnt op : Nat} {ops : List FormRs}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call bytecodeLabel B.i))
    (hF : GFacts rt σ0 m0 n { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } [] g st1.data)
    (hbl : ∀ s, GAt { r0 with fl := none } st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz,
      (A.regions g)[j]? = some (b, sz) → ∀ i < sz,
        InRegions ([] ++ (g 22, 624) :: (s.fl.push.rows.flatMap FormsShape.blocks ++
          s.fl.pull.rows.flatMap FormsShape.blocks ++ GShape.blocks { r0 with fl := none } s))
          (b + BitVec.ofNat 64 i))
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a)
    (hw : ∀ w ∈ [(r0.fo, 48), (oV, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(r0.fo, 48), (oV, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 10 Sy lim
      ([(r0.fo, 48), (oV, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ [(r0.fo, 48), (oV, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B 10) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r0.fo))
    (hr8 : Sy.reg .r8 = some (.ptr 0 oV)) (hrsi : (reg st1.data .rsi).toNat = pc)
    (hrdx : (reg st1.data .rdx).toNat = cnt) (hrcx : (reg st1.data .rcx).toNat = op)
    (hrec : ∀ q ∈ ({ r0 with fl := none } : GRecs).recs, ∀ w ∈ [(r0.fo, 48), (oV, 24)],
      q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fl := none } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { r0 with fl := some (f.bytecode pc cnt op ops) } []) g' st2) st1 := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi _ hrdi
  have hr81 := hreg .r8 oV hr8
  -- the records' shape: one vector
  have hshape : ∀ s, GAt { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } st1.data.dmem (fr0 m0) s →
      ∃ v0, s.vecs = [v0] ∧ s.vecs.getD 0 vD = v0 := fun s hat => by
    obtain ⟨v0, hv0⟩ := List.length_eq_one_iff.mp hat.1.2.1
    exact ⟨v0, hv0, by rw [hv0]; rfl⟩
  -- the records the call keeps
  have hkeep : ∀ s, GAt { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fl := none } st1.data.dmem (fr0 m0) { s with vecs := [] } := fun s hat => by
    obtain ⟨⟨ht, -, -⟩, hcol, -, hl, hfs⟩ := hat
    exact ⟨⟨ht, by simp [hvs0], fun i h => absurd h (by simp [hvs0])⟩, hcol, fun _ h => by simp at h, hl,
      fun i h h' => ⟨(hfs i h h').1, fun hz => (hfs i h h').2 (List.mem_append_left _ hz)⟩⟩
  refine Eventually.mono (g_callG (Sr := bytecodeStack Sr 0) (l := bytecodeLabel) (B := B) (σs := []) (res := [])
    (padF := fun _ => []) (r := { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] }) (rk := { r0 with fl := none })
    (r' := { r0 with fl := some (f.bytecode pc cnt op ops) }) (ws := [(r0.fo, 48), (oV, 24)])
    (Pc := fun σ s => BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length ops (s.vecs.getD 0 vD))
    (Qc := fun σ s => BytecodePost rt (bytecodeStack Sr 0) σ s.fl.push.buf s.fl.pull.buf f.push.length
      f.pull.length ops (s.vecs.getD 0 vD))
    (fun σ s => hbc _ 0 σ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 hAr (le_refl _) hBr hAl hBal hBb hbn hA
    hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv hrsp hrec hrec2 hg (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `bytecode`'s precondition
    obtain ⟨v0, hv0, hge⟩ := hshape s hat
    obtain ⟨⟨-, -, hvs⟩, -, hfl, -, -⟩ := hat
    obtain ⟨hfl, hcap⟩ := hfl f hfl0
    have hfv : FormsAt st1.data.dmem (off (fr0 m0) oV) ops v0 ∧ HeightsAt st1.data.dmem v0.buf.ptr ops.length 0 := by
      have := hvs 0 (by simp) (by simp [hv0])
      simp only [hv0, List.getElem_cons_zero] at this
      exact ⟨this.1, this.2 (by simp)⟩
    obtain ⟨hfv, hH⟩ := hfv
    -- the blocks the call takes: the `Flushes`' buffers and the operands'
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ v0.blocks
    let rest := (g 22, 624) :: (s.fl.push.rows.flatMap FormsShape.blocks ++ s.fl.pull.rows.flatMap FormsShape.blocks ++
      GShape.blocks { r0 with fl := none } { s with vecs := [] })
    have hL : ([] ++ (g 22, 624) :: s.blocks { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] }).Perm (bl ++ rest) :=
      List.perm_iff_count.mpr fun a => by
        simp [bl, rest, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hfl0, List.count_append,
          List.count_cons]
        omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ (g 22, 624) :: s.blocks { r0 with vs := [(oV, ops)], hz := r0.hz ++ [oV] } :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgs_of hpre hSr hrt hrsp hk0 hdf hrod (ws := [(r0.fo, 48), (oV, 24)])
      hw hwp hfl hcap (bl := v0.blocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => FormsShape.blocks_pos hx) hbp
    show BytecodePre rt (bytecodeStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf f.push.length f.pull.length ops
      (s.vecs.getD 0 vD) st1.data
    rw [hge]
    unfold BytecodePre
    rw [hrdi1, hr81]
    exact ⟨hE, hSelf, hfv, hH, hArgs, hCon⟩
  · -- the call takes the `Flushes`' buffers and the operands, keeps its rows and the other records
    obtain ⟨v0, hv0, hge⟩ := hshape s hat
    have hk := hkeep s hat
    obtain ⟨-, -, hfl, -, -⟩ := hat
    obtain ⟨hfl, -⟩ := hfl f hfl0
    let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ v0.blocks
    let Y := s.fl.push.rows.flatMap FormsShape.blocks ++ s.fl.pull.rows.flatMap FormsShape.blocks
    have hgo : ∀ {a}, InRegions (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24) a → InRegions gone a :=
      fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
    refine ⟨{ s with vecs := [] }, gone, Y, hk, List.perm_iff_count.mpr fun a => ?_, hbl _ hk,
      fun σ d2 hq => ?_⟩
    · simp [gone, Y, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, hv0, hfl0, List.count_append]
      omega
    beta_reduce at hq
    rw [hge] at hq
    obtain ⟨σ', bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hfL, hrest⟩ := hq
    dsimp only at hrest
    obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2⟩ := hrest
    refine ⟨σ', bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), _, hpost, fun a h => ?_,
      fun a h hg => ?_, ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_,
      hdf2, fun hagY hat2 => ?_⟩
    · rcases h with h | h
      · exact .inl ⟨(r0.fo, 48), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inr h
    · rcases h with h | h
      · exact hno a ⟨(reg st1.data .rdi, 48), List.mem_cons_self, h⟩
      · exact absurd h hg
    · rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · rcases hbP with rfl | hbP
          · exact .inr (.inr (hgo ⟨b, List.mem_append_left _ hb, inRange_add hi⟩))
          · exact ((hbP b hb).2.2 i hi).1.imp_right (Or.imp_right hgo)
        · rcases hbL with rfl | hbL
          · exact .inr (.inr (hgo ⟨b, List.mem_append_right _ hb, inRange_add hi⟩))
          · exact ((hbL b hb).2.2 i hi).1.imp_right (Or.imp_right hgo)
      · exact ((hfr b hb).2.2 i hi).1.imp_right (Or.imp_right fun h =>
          h.imp fun y hy => ⟨List.mem_append_right _ hy.1, hy.2⟩)
    · -- the `Flushes` with its new row
      rw [hrsi, hrdx, hrcx] at hfP hfL
      rw [hrdi1] at hvP hvL
      have hfl2 := hfl.pair (d' := d2.dmem) (FormssAt.mapped hfl.1) (FormssAt.mapped hfl.2) hagY hvP hvL hbyP
        hbyL hfP hfL
      obtain ⟨⟨ht2, hvl2, hvs2⟩, hc2, -, hl2, hfs2⟩ := hat2
      refine ⟨⟨s.t, s.cols, s.names, ⟨⟨bP', s.fl.push.rows ++ [sP]⟩, ⟨bL', s.fl.pull.rows ++ [sL]⟩⟩, s.forms, []⟩,
        ⟨⟨ht2, hvl2, hvs2⟩, hc2, fun f' hf => ?_, hl2, hfs2⟩, ?_⟩
      · obtain rfl := Option.some.inj hf
        exact ⟨hfl2, hcP, hcL⟩
      · refine List.perm_iff_count.mpr fun a => ?_
        simp [Y, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, List.count_append]
        omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
