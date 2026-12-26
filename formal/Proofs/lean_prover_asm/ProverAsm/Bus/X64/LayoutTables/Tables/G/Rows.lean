module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `tables`' phases G and F: a `Flushes` builder's call

`bytecode`, `memory_cols` and `memory` each take the `Flushes` on the frame, its two buffers and the blocks of the
forms moved in, and push one row (`RowsPost`). `g_rows` is that call for any of them: `g_callG`, the records the
call keeps given by the caller (`hsplit`), the precondition by the caller (`hPc`), the postcondition read as
`RowsPost` (`hQc`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The blocks of a `Flushes`' rows. -/
abbrev rowsBlocks (s : FlushesShape) : List (BitVec 64 × Nat) :=
  s.push.rows.flatMap FormsShape.blocks ++ s.pull.rows.flatMap FormsShape.blocks

/-- **A `Flushes` builder's call**, from a cut `A` of G to `B`: the records `r`, the `Flushes` `f` at the frame's
`r.fo`; the call (`Pc`, `Qc`, with `S'` bytes of stack) writes the frame's ranges `ws` (the `Flushes` first), takes
the `Flushes`' two buffers and the blocks `X s` of the forms moved in, and pushes the row `(push, pull)`
(`RowsPost`, `hQc`); the other records `rk` (no `Flushes`), at the shape `sk s` (`hsplit`), it keeps. -/
theorem g_rows {l : Label} {S' : Nat} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : S' + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true)
    {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) (hBr : B.rs = A.rs.take 10) (hAl : LabsOk A = true)
    (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat}
    {r rk : GRecs} {f : FlushesRs} (hfl : r.fl = some f) (hrk : rk.fl = none) (hfo : rk.fo = r.fo)
    (hcl : rk.cl = r.cl) (hbuf : rk.buf = r.buf)
    {push pull : List FormRs} {X : GShape → List (BitVec 64 × Nat)} {sk : GShape → GShape}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r [] g st1.data)
    (hsplit : ∀ s, GAt r st1.data.dmem (fr0 m0) s → GAt rk st1.data.dmem (fr0 m0) (sk s) ∧
      (s.blocks r).Perm (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s ++
        (rowsBlocks s.fl ++ (sk s).blocks rk)))
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions ([] ++ (r.rb g ++ (rowsBlocks s.fl ++ (sk s).blocks rk))) (b + BitVec.ofNat 64 i))
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ (r.fo, 48) :: ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 10 Sy lim (((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B 10) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ (r.fo, 48) :: ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (([] ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ [] ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQc : ∀ σ s d2, Qc σ s st1.data d2 → RowsPost rt S' σ (fr0 m0 + BitVec.ofNat 64 r.fo) s.fl.push.buf
      s.fl.pull.buf f.push.length f.pull.length push pull (X s) st1.data d2) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { rk with fl := some (f.pair push pull) } []) g' st2) st1 := by
  refine Eventually.mono (g_callG (Sr := S') (l := l) (B := B) (σs := []) (res := []) (padF := fun _ => []) (r := r)
    (rk := rk) (r' := { rk with fl := some (f.pair push pull) }) (ws := (r.fo, 48) :: ws) (Pc := Pc) (Qc := Qc)
    hspec hSr hpre hA0 hB0 hAr (le_refl _) hBr hAl hBal hBb hbn hA hm hpc hF hws hok hcv hrsp hrec hrec2 hg
    (fun _ => rfl) hPc (fun s hat => ?_) (Q := fun _ => True) (fun _ => trivial) hcl hbuf)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  obtain ⟨hk, hperm⟩ := hsplit s hat
  have hfl0 : FlushesAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 r.fo) f s.fl := (hat.2.2.1 f hfl).1
  let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s
  have hgo : ∀ {a}, InRegions (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24) a → InRegions gone a :=
    fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
  refine ⟨sk s, gone, rowsBlocks s.fl, hk, hperm, hbl s hat, fun σ d2 hq => ?_⟩
  obtain ⟨σ', bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hfL, hrest⟩ := hQc σ s d2 hq
  dsimp only at hrest
  obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2⟩ := hrest
  refine ⟨σ', bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), _, hpost, fun a h => ?_,
    fun a h hg => ?_, ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_,
    hdf2, fun hagY hat2 => ?_⟩
  · rcases h with h | h
    · exact .inl ⟨(r.fo, 48), List.mem_cons_self, h⟩
    · exact .inr h
  · rcases h with h | h
    · exact hno a ⟨(_, 48), List.mem_cons_self, h⟩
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
    have hfl2 := hfl0.pair (d' := d2.dmem) (FormssAt.mapped hfl0.1) (FormssAt.mapped hfl0.2) hagY hvP hvL hbyP
      hbyL hfP hfL
    refine ⟨{ sk s with fl := ⟨⟨bP', s.fl.push.rows ++ [sP]⟩, ⟨bL', s.fl.pull.rows ++ [sL]⟩⟩ },
      ⟨hat2.1, hat2.2.1, fun f' hf => ?_, hat2.2.2.2⟩, ?_⟩
    · obtain rfl := Option.some.inj hf
      refine ⟨?_, hcP, hcL⟩
      show FlushesAt d2.dmem (off (fr0 m0) rk.fo) _ _
      rw [hfo]
      exact hfl2
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, hrk, FlushesShape.blocks, FormssShape.blocks, List.count_append]
      omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
