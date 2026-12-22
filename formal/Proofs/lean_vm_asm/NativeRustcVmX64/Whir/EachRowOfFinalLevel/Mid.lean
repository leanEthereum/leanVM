module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Basic
public import NativeRustcVmX64.Whir.RowsMove

/-! Read back the query and the authenticated `Rows` descriptor, both outside the frame. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (Region)

set_option linter.concreteInstances false

public section

variable [Kraken.Labels] {a : Region} {q : BitVec 64} {rows : RowsW} {m0 m : MachineData} {mu j : Nat}

theorem query_word (h : EachRowFinalPre a q rows mu m0) {o : Nat} (hf : FR m0 o m)
    (hj : j < (qsOf m0).size) :
    NativeRustcVm.wordOf m.dmem (off (reg m0 .rsi) (8 * j)) = (qsOf m0)[j] := by
  have hsz := qs_size (m0 := m0)
  have hs := same_input (lay h) hf (pre_sin h)
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [off_add]; exact hs _ (by omega)]
  simp [qsOf, eachRowArgs, wordSlice]

set_option maxHeartbeats 600000 in
theorem query_env (h : EachRowFinalPre a q rows mu m0) (hf : FR m0 8 m) (low : Low m0 m.dmem)
    (h14 : reg m .r14 = qBytes j) (hj : j < (qsOf m0).size) {ret : BitVec 64} :
    let x := off (reg m0 .rsi) (8 * j)
    (EnvF m0 m [(x, 8)] ret).WF ∧ Match (EnvF m0 m [(x, 8)] ret) queryS m ∧
      (EnvF m0 m [(x, 8)] ret).load 1 0 8 = ((qsOf m0)[j]).toBitVec := by
  let x := off (reg m0 .rsi) (8 * j)
  let e := EnvF m0 m [(x, 8)] ret
  have hl := lay h
  have hq := pre_sin h
  have hsz := qs_size (m0 := m0)
  have hn : (reg m0 .rsi).toNat + 8 * (reg m0 .rdx).toNat ≤ 2 ^ 64 := hq.1.2
  have hxa : x.toNat = (reg m0 .rsi).toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
  have hap : Apart (fb m0) (F + 8) x 8 := by
    have ha := hl.apart0 hq.2
    unfold Apart at ha ⊢
    change (fb m0).toNat + (F + 8) ≤ _ ∨ _ ≤ (fb m0).toNat at ha
    rw [hxa]
    omega
  refine ⟨EachRow.envE_wf hl (Nat.zero_le _) hf.kept ?_ (List.pairwise_pair.mpr hap), ?_, ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨fun i hi ↦ by rw [off, NativeRustcVm.addr_add_add]; exact hf.kept _ (hq.1.1 _ (by omega)),
      by change x.toNat + 8 ≤ _; rw [hxa]; omega⟩
  · refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.match_rsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    have hw : saved m0 m.dmem 72 (reg m0 .rsi) := low (72, reg m0 .rsi) (by simp)
    have hp : e.load 0 72 8 = reg m0 .rsi := NativeRustcVmX64.Arrays.load_word hw
    change queryAddr.eval e = x + BitVec.ofInt 64 0
    have er : e.regs .r14 = qBytes j := h14
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, er, hp]
    rw [show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero]
  · rw [NativeRustcVmX64.Arrays.load8_eq]
    change (NativeRustcVm.wordOf m.dmem (off x 0)).toBitVec = _
    rw [off_zero, query_word h hf hj]

theorem rowsAt_of_fr (h : EachRowFinalPre a q rows mu m0) {o : Nat} (hf : FR m0 o m) :
    RowsAt m.dmem (reg m0 .rcx) a q rows := by
  have hl := lay h
  have hr := same_input hl hf (pre_rin h)
  refine Levels.rowsAt_move (pre_rows h) (fun i hi u hu ↦ ?_) (same_input hl hf (pre_ain h))
    (same_input hl hf (pre_qin h))
  refine NativeRustcVm.Layout.BytesAt.of_same hu (n := 8) (fun t ht ↦ ?_) (by rw [NativeRustcVm.length_wordBytes])
  rw [off, NativeRustcVm.addr_add_add]
  exact hr _ (by have : rowsBytes = 48 := rfl; omega)

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
