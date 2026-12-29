module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Rows

/-!
# A frame's records: a `Flushes` builder's call

`Tables.g_rows` for `Held`: `bytecode`, `memory_cols` and `memory` each take the `Flushes` on the frame, its two
buffers and the blocks of the forms moved in, and push one row (`RowsPost`). `held_rows` is that call for any of
them: `held_call`, the records the call keeps given by the caller (`hsplit`), the precondition by the caller (`hPc`),
the postcondition read as `RowsPost` (`hQc`), the words the call writes ghosts if the caller names them (`resM`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape rowsBlocks)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A `Flushes` builder's call**, from a cut `A` to `B`: the records `r`, the `Flushes` `f` at the frame's `r.fo`;
the call (`Pc`, `Qc`, with `S'` bytes of stack) writes the frame's ranges `ws` (the `Flushes` first), takes the
`Flushes`' two buffers and the blocks `X s` of the forms moved in, and pushes the row `(push, pull)` (`RowsPost`,
`hQc`); the other records `rk` (no `Flushes`), at the shape `sk s` (`hsplit`), it keeps. No block is being filled.
The words `resM` of `A`'s regions after the call are ghosts at `B`. -/
theorem held_rows {l : Label} {S' : Nat} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hC : Ctx F S [] σ0 m0) (hSr : S' + F ≤ S)
    {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop}
    {r rk : GRecs} {f : FlushesRs} (hfl : r.fl = some f) (hrk : rk.fl = none) (hfo : rk.fo = r.fo)
    {push pull : List FormRs} {X : GShape → List (BitVec 64 × Nat)} {sk : GShape → GShape}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
    (hstd : RegsOk F N σ0 S m0 A g) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : Held rt σ0 m0 F P r [] g st1.data)
    (hsplit : ∀ s, GAt r st1.data.dmem (frB F m0) s → GAt rk st1.data.dmem (frB F m0) (sk s) ∧
      (s.blocks r).Perm (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s ++
        (rowsBlocks s.fl ++ (sk s).blocks rk)))
    (hbl : ∀ s, GAt r st1.data.dmem (frB F m0) s → BlkIn N A g ([] ++ (rowsBlocks s.fl ++ (sk s).blocks rk)))
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ (r.fo, 48) :: ws, w.1 + w.2 ≤ F + 8) {lim resM : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] resM A B p Sy lim (((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] =
      true)
    (hcv : (A.dirty ++ lim ++ ((r.fo, 48) :: ws).map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (Tables.coveredP [] (exOf [] resM) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ (r.fo, 48) :: ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : RecsIn F rk)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC [] [] resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ([] ++ s.blocks r ++ σ0.live) →
      (∀ x ∈ [] ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (frB F m0) s → rspOf st1.data = frB F m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQc : ∀ σ s d2, Qc σ s st1.data d2 → RowsPost rt S' σ (frB F m0 + BitVec.ofNat 64 r.fo) s.fl.push.buf
      s.fl.pull.buf f.push.length f.pull.length push pull (X s) st1.data d2)
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC [] [] resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
      (fun g' d => Held rt σ0 m0 F Q { rk with fl := some (f.pair push pull) } [] g' d) g' st2 (rtRel σ0.own)) st1 := by
  refine held_call (l := l) (B := B) (σs := []) (res := []) (padF := fun _ => []) (r := r) (rk := rk)
    (r' := { rk with fl := some (f.pair push pull) }) (ws := (r.fo, 48) :: ws) (Pc := Pc) (Qc := Qc)
    hspec hC hSr hBl hBal hA hstd hm hpc hF hws hok hcv hrsp hrec hrec2 hbd (fun _ => rfl) hPc
    (fun s hat => ?_) hQg
  obtain ⟨hk, hperm⟩ := hsplit s hat
  have hfl0 : FlushesAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 r.fo) f s.fl := (hat.2.2.1 f hfl).1
  let gone := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ X s
  have hgo : ∀ {a}, InRegions (s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24) a → InRegions gone a :=
    fun h => h.imp fun y hy => ⟨List.mem_append_left _ hy.1, hy.2⟩
  refine ⟨sk s, gone, rowsBlocks s.fl, hk, hperm, hbl s hat, fun σ d2 hq => ?_⟩
  obtain ⟨σ', bP', bL', sP, sL, hpost, hvP, hvL, hcP, hcL, hbyP, hbyL, hfP, hfL, hrest⟩ := hQc σ s d2 hq
  dsimp only at hrest
  obtain ⟨-, hswap, hbP, hbL, hfr, -, hno, hdf2, hhk⟩ := hrest
  refine ⟨σ', bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), _, hpost, fun a h => ?_,
    fun a h hg => ?_, ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩, fun b hb i hi => ?_,
    hdf2, hhk, fun hagY hat2 => ?_⟩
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
        · exact ((hbP b hb).2.2 i hi).1
      · rcases hbL with rfl | hbL
        · exact .inr (.inr (hgo ⟨b, List.mem_append_right _ hb, inRange_add hi⟩))
        · exact ((hbL b hb).2.2 i hi).1
    · exact ((hfr b hb).2.2 i hi).1.imp_right (Or.imp_right fun h =>
        h.imp fun y hy => ⟨List.mem_append_right _ hy.1, hy.2⟩)
  · -- the `Flushes` with its new row
    have hfl2 := hfl0.pair (d' := d2.dmem) (Tables.FormssAt.mapped hfl0.1) (Tables.FormssAt.mapped hfl0.2) hagY hvP
      hvL hbyP hbyL hfP hfL
    refine ⟨{ sk s with fl := ⟨⟨bP', s.fl.push.rows ++ [sP]⟩, ⟨bL', s.fl.pull.rows ++ [sL]⟩⟩ },
      ⟨hat2.1, hat2.2.1, fun f' hf => ?_, hat2.2.2.2⟩, ?_⟩
    · obtain rfl := Option.some.inj hf
      refine ⟨?_, hcP, hcL⟩
      show FlushesAt d2.dmem (off (frB F m0) rk.fo) _ _
      rw [hfo]
      exact hfl2
    · refine List.perm_iff_count.mpr fun a => ?_
      simp [GShape.blocks, hrk, FlushesShape.blocks, FormssShape.blocks, List.count_append]
      omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
