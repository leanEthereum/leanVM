module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.First

/-!
# A slot trampoline's epilogue

`epi_run`: from `EpiAt`, `b12` puts the slot back, `Some` of the claim's sum (`outBytes`: the tag
`1`, then the sum's `F192`s), pops the saved registers and returns.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters
open ProverX64V3Clmul.Calib (frameEnv frame_add frame_rsp load_ret)

@[expose] public section

/-- The bytes the epilogue puts in the slot: the tag `1`, then the sum. -/
def outBytes (xs : List E) : List UInt8 :=
  LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64) ++ xs.flatMap E.toBytes

end

public section

section
variable [Host] {tc : TrampCode} {k S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
  {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)}
  {Q : Nat → DataMem → Prop} {dT : DataMem}

/-- **The epilogue**: the slot put back, the saved registers popped, back at the return address. -/
theorem epi_run (hp : Placed tc.code k) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hok : OutsOk y tasks W val out outs Q) (hT : MemOk (3 * tc.m3) S σ m dT) {st : MachineState}
    (h : EpiAt tc k S y val out c m dT st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      (∀ i < 8 + 32 * (3 * tc.m3), st'.data.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) =
        some ((outBytes (acc y val c dT c.stop)).getD i 0)) ∧
      SameOutside st.data.dmem st'.data.dmem (y.SlotB c.worker) ∧
      Kept st.data.dmem st'.data.dmem ∧ st'.data.df = false) st := by
  have hn := hx.hn
  have hk3 := hx.hk
  have h1 := hx.rsp_ge
  have hfS := hx.fr_le
  have hfb := hx.fb_toNat
  have hsl := hx.slot_lt
  have hfr48 : 48 ≤ fr (3 * tc.m3) := by unfold fr; omega
  let env := frameEnv m st.data (fr (3 * tc.m3)) [(y.slot c.worker, 8 + 32 * (3 * tc.m3))]
  have hkept : KeptOff σ.own m.dmem st.data.dmem := fun q hno hq ↦
    h.mid.2 q (eT_kept hok.loc _ q (hT.kept q hno hq))
  have Js : ∀ i < 8 + 32 * (3 * tc.m3), JS y cell inputs W (y.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    hx.slotB_JS (hx.slotB_add hi)
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hx.frame_mid hok hT h.mid, hx.frame_noWrap⟩,
      ⟨fun i hi ↦ hkept _ (hx.offRt _ (.inl (Js i hi))).1 (hx.slot_mapped i hi), hsl⟩, trivial⟩
      (List.pairwise_pair.mpr (hx.frame_apart (by omega) Js))
  have hm : Match env (exitS (3 * tc.m3)) st.data :=
    match_withY (match_ofMachine (m := st.data) (regions := [(fb (3 * tc.m3) m, fr (3 * tc.m3) + 8), (y.slot c.worker, 8 + 32 * (3 * tc.m3))])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [fr (3 * tc.m3) + 8, 8 + 32 * (3 * tc.m3)])
      (known := [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, rfl, trivial⟩
      ⟨by show rspOf st.data = fb (3 * tc.m3) m + BitVec.ofInt 64 8; rw [h.sp]; rfl,
        by show reg st.data .r12 = y.slot c.worker + BitVec.ofInt 64 0; rw [h.r12]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial trivial) (fun _ ↦ rfl) h.ym
  refine exec_at (blk_at hp (i := 12) (by decide)) tc.r12 hwf (fun _ h ↦ by cases h) h.pc hm
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hrbx, hr12, hr13, hr14, hr15, hrbp, hrsp, htag, hlanes, hwr⟩ := tc.f12
  -- The frame's top, the saved registers and the return address, is as at `dT`.
  have htop : ∀ o, fr (3 * tc.m3) - 48 ≤ o → o < fr (3 * tc.m3) + 8 →
      st.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) = dT.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) := by
    intro o ho1 ho2
    have hin : InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3) + 8) (fb (3 * tc.m3) m + BitVec.ofNat 64 o) :=
      inRange_add_lt ho2 (by have := hx.frame_noWrap; omega)
    rw [h.mid.1 _ fun hl ↦ hl.elim (fun hl ↦ by rw [low_iff hx, hx.fb_add_toNat ho2] at hl; omega)
      (fun hs ↦ hx.frame_notJS hin (hx.slotB_JS hs))]
    exact eT_same hok.loc fun j _ hj hw ↦ hx.frame_notJS hin
      (.inr (.inr (.inr (hok.inW j (lt_of_lt_of_le hj hx.claim.2.1) _ hw))))
  have hload : ∀ (o : Nat) (r : Reg64), fr (3 * tc.m3) - 48 ≤ o → o + 8 ≤ fr (3 * tc.m3) →
      WordAt dT (fb (3 * tc.m3) m + BitVec.ofNat 64 o) 8 (reg m r).toNat → (Sym.load 0 o 8).eval env = reg m r := by
    intro o r ho1 ho2 hw
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (hw.of_agree fun t ht ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact htop _ (by omega) (by omega))
  have hb1 : env.regions[1]? = some (y.slot c.worker, 8 + 32 * (3 * tc.m3)) := rfl
  have hwr1 : ∀ i < 8 + 32 * (3 * tc.m3), ∀ v t, findWrite 1 i (tc.s 12).mem = some (v, t) →
      st'.data.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) = some (Sym.byteOf (v.eval env) t) := by
    intro i hi v t hf
    rw [hm'.mem 1 _ _ hb1 i hi]
    unfold memByte
    rw [hf]
  have hlen : (acc y val c dT c.stop).length = y.k :=
    length_accAt hok.len _ (SlotView.length_vals _ _) _
  refine ⟨?_, ?_, fun r hr ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_, hm'.kept hwf, hm'.df.trans h.df⟩
  · simp only [PcOk, Sym.eval] at hpc'
    rw [hpc']
    refine load_ret (ProverX64V3Clmul.Runtime.StackOk.mono hx.st hfS) fun j hj ↦ ?_
    rw [← frame_add (m0 := m) (fr (3 * tc.m3)) j, htop _ (by omega) (by omega), frame_add]
    exact hT.ret j hj
  · exact (hm'.regs .rsp _ hrsp).trans (frame_rsp (m := st.data) (fr (3 * tc.m3)) 8)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hT.saves
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs _ _ hrbx).trans (hload _ _ le_rfl (by omega) s1)
    · exact (hm'.regs _ _ hrbp).trans (hload _ _ (by omega) (by omega) s6)
    · exact (hm'.regs _ _ hr12).trans (hload _ _ (by omega) (by omega) s2)
    · exact (hm'.regs _ _ hr13).trans (hload _ _ (by omega) (by omega) s3)
    · exact (hm'.regs _ _ hr14).trans (hload _ _ (by omega) (by omega) s4)
    · exact (hm'.regs _ _ hr15).trans (hload _ _ (by omega) (by omega) s5)
  · rcases Nat.lt_or_ge i 8 with hi8 | hi8
    · rw [hwr1 i hi _ _ (htag i hi8)]
      show some (Sym.byteOf (reg st.data .r13) i) = _
      rw [h.r13, outBytes, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega),
        wordBytes_getElem? _ hi8]
      rfl
    · obtain ⟨r, j, t, hr, hj, ht, rfl⟩ : ∃ r j t, r < (3 * tc.m3) ∧ j < 4 ∧ t < 8 ∧ i = 8 + 32 * r + 8 * j + t :=
        ⟨(i - 8) / 32, (i - 8) % 32 / 8, (i - 8) % 8, by omega, by omega, by omega, by omega⟩
      rw [hwr1 _ hi _ _ (hlanes r hr j hj t ht)]
      show some (Sym.byteOf (lane64 (st.data.zmms.get512 (ymm r)) j) t) = _
      rw [h.ym r hr j (by omega), ite_eq_left_of_eq_true _ _ (eq_true hj), outBytes,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
      simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
      rw [show 8 + 32 * r + 8 * j + t - 8 = 8 * (4 * r + j) + t by omega,
        flatMap_toBytes_word _ (by rw [hlen]; omega) ht]
      rfl
  · refine hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, hb1', hb2'⟩ ↦ hp ?_
    obtain ⟨hr, hle⟩ := hwr w hw
    rw [hr, hb1, Option.some.injEq, Prod.mk.injEq] at hbs
    obtain ⟨rfl, rfl⟩ := hbs
    unfold SlotView.SlotB
    rw [hx.slotB_len, Sym.inRange_iff hsl]
    omega

end

end

end ProverAsm.Bus.X64.Products.Tramp
