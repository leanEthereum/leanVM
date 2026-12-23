module

public import ProverAsm.Bus.X64.Balance.Decompose.BkNext

/-!
# `prove_balance`'s blocks loop: the side's end with no jobs

The leaf of `cH s`'s walk at the blocks' end (the next block the end, so `b + 1` the blocks' count, `blocks_done`)
with no jobs (ghost 83 zero) and none allocated (84 zero) is the side's end (`cS_done`): the sides loop's pass is
done, `PH s b` gives `PDec (s + 1)` (`pdec_succ_done`). With no jobs the side proves nothing past its blocks: its
forms are the blocks loop's, the claims as they were (`sidesRun_succ_done`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus ProverAsm.Model.Bus.Balance
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

/-- **The sides loop's next pass at a side whose blocks leave no jobs**: its forms the blocks loop's, the claims as
they were. -/
theorem sidesRun_succ_done {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hj : (blocksRun a r s cs (sideBlks a s).length).2 = [])
    (hr : transcriptRun (sidesRun a r s) sp = some ((fs, cs), sp', bs)) :
    transcriptRun (sidesRun a r (s + 1)) sp =
      some ((fs ++ [(blocksRun a r s cs (sideBlks a s).length).1], cs), sp', bs) := by
  rw [sidesRun, transcriptRun_bind, hr, Option.bind_some, sideProve_eq, hj]
  simp
  rfl

/-- Two offsets `0 < i < j ≤ 2⁶⁴` from one address are different addresses. -/
theorem off_ne {x : BitVec 64} {i j : Nat} (hi : 0 < i) (hij : i < j) (hj : j ≤ 2 ^ 64) : off x i ≠ off x j := by
  intro h
  have := congrArg (· - x) h
  simp only [off, BitVec.add_comm x, BitVec.add_sub_cancel] at this
  have := congrArg BitVec.toNat this
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The blocks' end**: the next block's address (`40` past ghost 85) the blocks' end makes `b + 1` the blocks'
count. -/
theorem blocks_done (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {d : MachineData} (hP : PH rt S σ0 m0 a s b g d)
    (hend : BitVec.ofNat 64 40 + g 85 =
      g (57 + 7 * s) + (g (58 + 7 * s) + g (58 + 7 * s) * BitVec.ofNat 64 4) * BitVec.ofNat 64 8) :
    b + 1 = (sideBlks a s).length := by
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -,
    hbf⟩ := hP
  obtain ⟨hb, -, h85, -⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨-, hX2, -⟩ := hsd s hs
  have hnw := (side_blocks h hs hin).1
  unfold NoWrap at hnw
  rw [off40 (hX2.trans (sideBlocks_len h hs)), h85, off_succ40] at hend
  refine (Nat.lt_or_ge (b + 1) (sideBlks a s).length).elim (fun hlt => absurd hend (off_ne (by omega) ?_ ?_))
    fun hge => by omega
  · omega
  · omega

/-- **The blocks' end at the last block**: `b + 1` the blocks' count makes the next block's address the blocks' end
(the converse of `blocks_done`). -/
theorem blocks_end (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {d : MachineData} (hP : PH rt S σ0 m0 a s b g d) (hlen : b + 1 = (sideBlks a s).length) :
    BitVec.ofNat 64 40 + g 85 =
      g (57 + 7 * s) + (g (58 + 7 * s) + g (58 + 7 * s) * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 := by
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -,
    hbf⟩ := hP
  obtain ⟨-, -, h85, -⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨-, hX2, -⟩ := hsd s hs
  rw [off40 (hX2.trans (sideBlocks_len h hs)), h85, off_succ40, hlen]

/-- **A side's end with no jobs**: `PH s b`'s facts at the blocks' last (`b + 1` their count), no jobs (ghost 83
zero) and no block written, give `PDec (s + 1)`. -/
theorem pdec_succ_done {s b : Nat} (hs : s < 3) (hlen : b + 1 = (sideBlks a s).length)
    {W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} (h83 : g 83 = 0)
    (hW : W g = []) (hP : PSide rt S σ0 m0 a s W (BlkFacts m0 a s b fun r cs => blocksRun a r s cs (b + 1)) g d) :
    PDec rt S σ0 m0 a (s + 1) g d := by
  obtain ⟨hdf, hin, hag, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', L, hrun, hT, hWf,
    hB, hC, hF, hO, hQ⟩ := hP
  rw [hW] at hT hB hWf
  obtain ⟨-, -, -, -, -, -, -, hFs, hJ, -⟩ := hQ
  rw [hlen] at hFs hJ
  have hj : (blocksRun a (w, beta, zeta) s cs (sideBlks a s).length).2 = [] :=
    List.eq_nil_of_length_eq_zero (by rw [← hJ.1, h83]; rfl)
  have hlen' := sidesRun_length hrun
  refine ⟨hdf, hin, hag, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL,
    fs ++ [(blocksRun a (w, beta, zeta) s cs (sideBlks a s).length).1], cs, sp', bytes', L, sidesRun_succ_done hj hrun,
    hT, hWf, hB, hC, fun l hl => ?_, fun l h1 h2 => hO l (by omega) h2,
    fun h3 => hO (s + 1) (by omega) h3⟩
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge l s with hl' | hl'
  · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact hF l hl'
  · obtain rfl : l = s := by omega
    rw [List.getElem?_append_right (by omega), hlen', Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact hFs

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The side's end with no jobs**: from `cH s` at the blocks' end, no jobs (ghost 83) and none allocated, to `cS s`,
`PH s b` to `PDec (s + 1)`. -/
theorem cS_done (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cH s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cS s).i))
    (hok : cHSChk s Sy = true)
    (h83 : (SBool.cmp .eq .W64 (.var 83) (.lit 0)).eval ((cH s).envAt k g st.data) = true)
    (h84 : (SBool.cmp .eq .W64 (.var 84) (.lit 0)).eval ((cH s).envAt k g st.data) = true)
    (hend : (SBool.cmp .eq .W64 (addS (.lit 40) (.var 85))
      (addS (Balance.sv s 57) (mulS (addS (Balance.sv s 58) (mulS (Balance.sv s 58) (.lit 4))) (.lit 8)))).eval
        ((cH s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st' := by
  simp only [cHSChk, Bool.and_eq_true] at hok
  obtain ⟨he, hcv⟩ := hok
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he
    exact he.1.1.2
  have hv : ((cH s).envAt k g st.data).vars = g := rfl
  have hend' := cond_true hend
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Balance.sv, hv] at hend'
  have hP := hA.p
  have hlen := blocks_done h hs hP hend'
  refine hA.next (σ := []) (p := 7) (lim := limO) hm hpc he (fresh2_none (by rw [cS_rs]; decide))
    (fun q hq => by rw [cS_aliases] at hq; cases hq) (fun q hq => ?_) (fun x hx => ?_)
    (pdec_succ_done hs hlen (cond_true h83) (by rw [jobsW, ite_eq_left_iff]; exact fun hn => absurd (cond_true h84) hn)
      (psideO_leaf h hS (by omega) hA (region0 (cH_rs0 s) (base17 hA)) hP hm hw (fun _ _ => rfl) rfl
        fun _ _ _ L _ hB hag hq => by
          obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hq
          have hnw := hB.nw
          exact ⟨q1, q2, q3, q4, q5, q6, q7,
            q8.keep (fun x hx => hnw x (List.mem_append_right _ hx)) fun q hq => hag q hq.right,
            q9.keep hnw hag fun x hx => List.mem_append_left _ hx, q10⟩))
  · rw [cS_bounds] at hq
    exact alignD_ok h hS (region0 (cS_rs0 s) (base17 hA)) q hq
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

end

end

end ProverAsm.Bus.X64.Balance.Decompose
