module

public import ProverAsm.Commit.X64.RunLayers.Oct.Entry

/-!
# The radix-8 closure: the calls to `twiddle`

From `c11`, `c66` and `c71` the closure calls `twiddle(self, layer, gb)`,
`twiddle(self, layer + 1, 2 gb)` and `twiddle(self, layer + 2, 4 gb)`, `gb = sub · num_blocks + b`,
with the frame below RSP; `twiddle`'s contract (`TwiddleSpec`, 24 bytes of stack) returns the
twiddle in RAX (ghosts `30`, `31`, `32` at `c66`, `c71`, `c78`); `tw_call` is the call from any of
them: `RunLayers.tw_call` (`RunLayers/Layout.lean`) with `R14`'s regions, `G11`'s ghosts and the
aliases `twAl`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **A call to `twiddle`** from a cut `A` with `R14`'s regions to `B`, its result RAX in ghost `j`:
`twiddle(self, L, blk)`, `B`'s facts given. -/
theorem tw_call (htw : TwiddleSpec) (h : OctPre S a m0) (hS : 1600 ≤ S)
    {A B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH A P g st) (hb0 : OctBase S a m0 st.data)
    (hG : G11 a m0 g) (hAR : A.rs = rs14) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call twiddleLabel B.i))
    (hBR : B.rs = rs14) (hBal : B.aliases = twAl) (hBbd : B.bounds = bnds) {j : Nat} (hj : 30 ≤ j)
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 30 ≤ q.1)
    (hok : callOk2 σ [(.rax, j)] [] A B 14 Sy [(4, 0, 1384)] [] [] = true)
    (hcov : (A.dirty ++ [(4, 0, 1384)] ++ []).all (covered σ (exOf [(.rax, j)] []) A B) = true)
    (h40 : gOf σ (A.envAt k g st.data) 40 = a.self) (hj40 : j ≠ 40)
    (hrsp : Sy.reg .rsp = some (.ptr 4 0)) {L blk : Nat} (vrdi : NativeRustcX64.reg st1.data .rdi = a.self)
    (vrsi : (NativeRustcX64.reg st1.data .rsi).toNat = L)
    (vrdx : (NativeRustcX64.reg st1.data .rdx).toNat = blk) (hL : L < a.N) (hblk : blk < 2 ^ L)
    (hQ : ∀ (d2 : MachineData) (g2 : Nat → BitVec 64), OctBase S a m0 d2 → G11 a m0 g2 →
      (∀ i, i ≠ j → g2 i = gOf σ (A.envAt k g st.data) i) →
      g2 j = (twiddleOf a.N L blk).lane.toBitVec → Q g2 d2) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k m0 48 (Out 1384 S m0) NoH B Q g' s) st1 := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans hrdi
  have hG2 : ∀ g2 : Nat → BitVec 64, (∀ i, i ≠ j → g2 i = gOf σ (A.envAt k g st.data) i) →
      G11 a m0 g2 := fun g2 hg2' => by
    have hg2 : ∀ i < 30, g2 i = g i := fun i hi =>
      (hg2' i (by omega)).trans (gOf_below hi fun q hq => hσ q hq)
    obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
    exact ⟨⟨(hg2 18 (by omega)).trans g18, (hg2 19 (by omega)).trans g19,
      (hg2 20 (by omega)).trans g20, (hg2 21 (by omega)).trans g21, (hg2 22 (by omega)).trans g22,
      (hg2 25 (by omega)).trans g25, (hg2 26 (by omega)).trans g26, (hg2 27 (by omega)).trans g27,
      (hg2 28 (by omega)).trans g28⟩, (hg2 23 (by omega)).trans g23, (hg2 24 (by omega)).trans g24,
      (hg2 29 (by omega)).trans g29⟩
  refine RunLayers.tw_call htw h hS R14_ok rfl rfl rfl hA hb0 (rs14_R hAR h17 h5 hG)
    (by rw [hAR]; decide) hm hpc (hBR.trans hAR.symm) hBbd hj hσ (by rw [hAR]; decide) hok hcov hrsp
    vrdi vrsi vrdx hL hblk (fun d2 g2 hb2 hg2' hR2 => ?_)
    fun d2 g2 hb2 hg2' hres => hQ d2 g2 hb2 (hG2 g2 hg2') hg2' hres
  intro q hq
  rw [hBal] at hq
  simp only [twAl, cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false,
    List.cons_append, List.nil_append] at hq
  have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      wordOf d2.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb2 (x := (a.env, 72)) (by simp [offs]) ho hv
  have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
      o + 8 ≤ 16 → wordOf d2.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat :=
    fun o v hv ho => cell_word h hb2 (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 exact alias_load hR2 rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
  iterate 2 exact alias_load hR2 rfl rfl (hwg _ _ (by simp [OctArgs.cells]) (by omega))
  · exact alias_load hR2 rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))
  show g2 40 = (B.envAt k g2 d2).base 13 + BitVec.ofInt 64 0
  rw [show (B.envAt k g2 d2).base 13 = _ from base_of hR2 13, hg2' 40 (Ne.symm hj40), h40]
  simp [R14, R10]
end

end

end ProverAsm.Commit.X64.RunLayers.Oct
