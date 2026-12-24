module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.CopyRun

/-!
# `next_level`'s trampoline: a task (x86-64)

- `copy_tail` (`wX`, `L19`): the next task in R14, `memcpy` of the `t` bytes left: the chunk's `L`
  bytes the stage's (`CopyEnd`), at directive `31`.
- `next_step` (`wN`): `sfence`, then the next task's head or, after the claim's last, the
  epilogue; the chunk holds task `t`'s values (`ChunksView.Done.step`), the saved registers' and
  `stop`'s words kept.
- `task_step`: from the task loop's head, the head (`head_call`), `products_into` (`pi_call`), the
  copy (`copy1`, `copy_mid`, `copy_tail`) and `next_step`; or a stop entry.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.ChunksArith (add1_apply)
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Witness.X64.Tramp (Copied Copied.pre)
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF load_word cmp_eq_ofNat ev_bin ev_reg ev_lit ev_var
  ev_cmp)

@[expose] public section

/-- The ghosts at `L19`: as `mVars`, the loop's bound `B` (`47`). -/
def xVars (m : MachineData) (y : ChunksView) (t : Nat) : Nat → BitVec 64 :=
  gv [(44, BitVec.ofNat 64 (Lof y t - hof y t)), (41, dOf y t), (45, BitVec.ofNat 64 (hof y t)),
    (46, sg m), (47, BitVec.ofNat 64 (bof y t))]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **The copy's tail**: from `L19` with `h + B` bytes copied, the next task in R14 and `memcpy` of
the bytes left: the chunk's `L` bytes copied, at directive `31`. -/
theorem copy_tail (hp : Placed code k) (hmc : MemcpySpec Sm)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} (ht : t < cl.stop)
    {d5 : DataMem} (hk5 : Kept m.dmem d5)
    (hd5 : ∀ q, ¬ scratch m S q → ¬ y.Dst q → d5.get? q = m.dmem.get? q) {st : MachineData}
    (hs : Stage m S y t (hof y t + bof y t) d5 st) (hax : reg st .rax = BitVec.ofNat 64 (bof y t)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 31) ∧ CopyEnd m S y t d5 st'.data)
      ⟨st, Host.addrOf (k + 20)⟩ := by
  have N := hx.copyNums ht
  have := N.fN; have := N.rN; have := N.rS; have := N.hS; have := N.cf; have := N.L1; have := N.dN
  obtain ⟨hh1, hh2, hh3, -⟩ := N.hofs
  have hparts := (copy_parts y t).1
  have hL8 : Lof y t % 8 = 0 := by unfold Lof; omega
  have hBm : bof y t % 64 = 0 := by unfold bof; omega
  have hkd : Kept m.dmem st.dmem := hk5.trans hs.kept
  -- `memcpy`'s GOT slot: off the claim's stack and the destination.
  have hgot := hx.got_word (d := st.dmem) fun q h1 h2 ↦ by
    rw [hs.so q fun hq ↦ hq.elim (fun hc ↦ h2 (hx.chunk_dst (t := t) (by unfold InRange at hc ⊢; omega)))
      fun hw ↦ h1 (hx.wc_scratch hw)]
    exact hd5 q h1 h2
  set env := xT.env st [(fb m, 12376), (gotAddr "memcpy", 8)] (xVars m y t)
    (Host.addrOf (k + 31)).toBitVec with henv
  have hwf : env.WFRo := frame_wf (by intro r h0 hr'; simp [xT] at hr' ⊢; omega)
    (hx.fb_mapped.of_kept hkd) hx.fb_nw fun e he ↦ by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hgot.1, hx.got_nw, hx.got_apart⟩
  have v44 : env.vars 44 = BitVec.ofNat 64 (Lof y t - hof y t) := rfl
  have v41 : env.vars 41 = dOf y t := rfl
  have v45 : env.vars 45 = BitVec.ofNat 64 (hof y t) := rfl
  have v46 : env.vars 46 = sg m := rfl
  have v47 : env.vars 47 = BitVec.ofNat 64 (bof y t) := rfl
  have hm : Match env xT.S st := by
    refine Tpl.match_of ⟨rfl, rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [xT] at hp)
      (fun p hp ↦ by simp [xT] at hp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
      (fun p hp ↦ by simp [xT] at hp)
    · simp only [xT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs.sp.trans (ptr0_eval 8).symm
      · exact hs.r12
      · exact hs.r13
      · exact hs.r15
      · exact hs.rbp
      · exact hax
    · simp only [xT, List.mem_singleton] at hp
      subst hp
      exact got_alias
    · simp only [xT, List.mem_singleton] at hw
      subst hw
      exact got_known hgot hi
  refine walk_then hp wX hwf ⟨rfl, trivial⟩ (by rw [offsets.2.2.1]) hm ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hl
  obtain ⟨X1, X2, X3, X4, X5, X6, X7⟩ := wX_S0
  have r1 : ∀ {r : Reg64} {e : Sym}, wX.S0.reg r = some e → reg st1.data r = e.eval env :=
    fun he ↦ hm1.regs _ _ he
  -- `h | B = h + B`, the copy's offset.
  have ebh : bhS.eval env = BitVec.ofNat 64 (hof y t + bof y t) := by
    show BinOp.apply .or .W64 (env.vars 47) (env.vars 45) = _
    rw [v47, v45]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact or_add hBm (by omega) hh2
  have hdi1 : reg st1.data .rdi = dOf y t + BitVec.ofNat 64 (hof y t + bof y t) := by
    refine (r1 X1).trans ?_
    show BinOp.apply .add .W64 (bhS.eval env) (env.vars 41) = _
    rw [ebh, v41]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have hsi1 : reg st1.data .rsi = sg m + BitVec.ofNat 64 (hof y t + bof y t) := by
    refine (r1 X2).trans ?_
    show BinOp.apply .add .W64 (bhS.eval env) (env.vars 46) = _
    rw [ebh, v46]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have hdx1 : (reg st1.data .rdx).toNat = tof y t := by
    rw [r1 X3]
    show (BinOp.apply .and .W32 (env.vars 44) (BitVec.ofNat 64 56)).toNat = _
    rw [v44, and56 (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hr14 : reg st1.data .r14 = BitVec.ofNat 64 (t + 1) := by
    refine (r1 X4).trans ?_
    show BinOp.apply .add .W64 (reg st .r14) (BitVec.ofNat 64 1) = _
    rw [hs.r14]
    exact add1_apply
  have hsp1 : rspOf st1.data = fb m := (r1 X6).trans ((ptr0_eval 0).trans (BitVec.add_zero _))
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept_ro hwf)
  -- The walk writes the return slot.
  have s01 : SameOutside st.dmem st1.data.dmem (Wc m S) :=
    (hm1.sameOutside_within hwf X7).mono fun q hq ↦ by
      obtain ⟨o, ho, h1, h2⟩ := within_fb (env := env) (fbv := fb m) (n := 12376) rfl (by simp) hq
      simp only [List.mem_singleton] at ho
      subst ho
      unfold Wc
      simp only at h1 h2
      omega
  refine copy_call hmc hx ht (c := hof y t + bof y t) (n := tof y t) (by omega) hpc1 hk1 hsp1 hdi1
    hsi1 hdx1 (hm1.df.trans hs.df) fun st2 hpc2 hrsp2 c12 s12 k12 sv12 hdf2 ↦ .done _ ⟨hpc2, ?_⟩
  have c12' : Copied st.dmem st2.data.dmem (dOf y t + BitVec.ofNat 64 (hof y t + bof y t))
      (sg m + BitVec.ofNat 64 (hof y t + bof y t)) (tof y t) :=
    Copied.pre s01 c12 fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact N.wc_s (by omega)
  obtain ⟨cpj, soj⟩ := N.join (by omega) hs.cp hs.so c12'
    ((s01.trans s12).mono fun q hq ↦ hq.elim .inr id)
  rw [hparts] at cpj soj
  exact ⟨hrsp2, (sv12 .r14 rfl).trans hr14, (sv12 .rbx rfl).trans ((r1 X5).trans hs.rbx), cpj, soj,
    hs.kept.trans ((hm1.kept_ro hwf).trans k12), hdf2⟩

/-- **After the copy**: `sfence`, then the next task's head, or the epilogue after the claim's last
task; task `t`'s values at its chunk. -/
theorem next_step (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} {st : MachineState}
    (hl : LoopAt k S y (vals cur y) cl m t st) {d5 : DataMem} (hmid : Mid m S y t st.data.dmem d5)
    (hstage : EsAt d5 (sg m) (vals cur y t)) {d : MachineData} (he : CopyEnd m S y t d5 d) :
    Eventually (step1 Host.exe) (fun st' ↦ Next k S y (vals cur y) cl m t st')
      ⟨d, Host.addrOf (k + 31)⟩ := by
  have hsame := hmid.1.trans he.so
  have hk : Kept st.data.dmem d.dmem := hmid.2.trans he.kept
  have hkm : Kept m.dmem d.dmem := fun q hq ↦ hk q (hl.done.2 q hq)
  have hsv : Saves m d.dmem := fun j hj ↦ hx.frame_keep hsame (.inr (by
    simp only [saveOffs, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (hl.sv j hj)
  have hstop : WordAt d.dmem (fb m + BitVec.ofNat 64 8) 8 cl.stop :=
    hx.frame_keep hsame (.inl ⟨le_rfl, le_rfl⟩) hl.stop
  -- Task `t`'s values at its chunk.
  have hlen : ((vals cur y t).flatMap E.toBytes).length = Lof y t := by
    rw [ChunksView.length_flatMap_toBytes, fits hx.len4 t]
    rfl
  have hD : y.Done (vals cur y) m.dmem cl (scratch m S) (t + 1) d.dmem := by
    refine ChunksView.Done.step (fits hx.len4) hx.inv.2.2.1 hl.ht.1 hl.done
      (hsame.mono fun q hq ↦ ?_) (fun i hi ↦ (he.cp i (hlen ▸ hi)).trans (hstage.2 i hi)) hk
    rcases hq with (hL | hc) | (hc | hW)
    · exact .inr (hx.low_scratch hL)
    · exact .inl hc
    · exact .inl hc
    · exact .inr (hx.wc_scratch hW)
  -- `wN`.
  set env := nT.env d [(fb m, 12376)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WFRo := frame_wf (by intro r h0 hr; simp at hr; omega) (hx.fb_mapped.of_kept hkm)
    hx.fb_nw (by simp)
  have hm : Match env nT.S d := by
    refine Tpl.match_of ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [nT] at hp)
      (fun p hp ↦ by simp [nT] at hp) (fun p hp ↦ by simp [nT] at hp) (fun w hw ↦ by simp [nT] at hw)
      (fun p hp ↦ by simp [nT] at hp)
    simp only [nT, List.mem_singleton] at hp
    subst hp
    exact he.sp.trans (ptr0_eval 8).symm
  have hstop64 : cl.stop < 2 ^ 64 := by rw [← hx.rdx]; exact (reg m .rdx).isLt
  have ht := hl.ht
  have hcond : (SBool.cmp .eq .W64 (.reg .r14) (.load 0 8 8)).eval env = decide (t + 1 = cl.stop) := by
    rw [ev_cmp, ev_reg, load_word (x := fb m + BitVec.ofNat 64 8) rfl hstop]
    show CmpOp.apply .eq .W64 (reg d .r14) _ = _
    rw [he.r14]
    exact cmp_eq_ofNat (by omega) hstop64
  obtain ⟨N0sp, N0bx, N0r14, N0mem⟩ := wN_S0
  have common : ∀ st' : MachineState, Match env wN.S0 st'.data →
      rspOf st'.data = fb m + BitVec.ofNat 64 8 ∧ Saves m st'.data.dmem ∧
        y.Done (vals cur y) m.dmem cl (scratch m S) (t + 1) st'.data.dmem ∧ st'.data.df = false ∧
        st'.data.dmem = d.dmem := fun st' hm' ↦ by
    have hmem : st'.data.dmem = d.dmem := hm'.dmem_eq_ro hwf N0mem
    exact ⟨(hm'.regs _ _ N0sp).trans (ptr0_eval 8), hmem ▸ hsv, hmem ▸ hD, hm'.df.trans he.df, hmem⟩
  refine walk_then hp wN_leaves hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩
  · -- the claim's last task: the epilogue
    have hc1 : (SBool.cmp .eq .W64 (.reg .r14) (.load 0 8 8)).eval env = true := hc.1
    rw [hcond] at hc1
    have heq : t + 1 = cl.stop := of_decide_eq_true hc1
    obtain ⟨hsp', hsv', hD', hdf', -⟩ := common st' hm'
    refine .done _ (.inr ⟨heq, ?_, hsp', hsv', heq ▸ hD', hdf'⟩)
    rw [offsets.2.2.2]
    exact hpc'
  · -- the next task
    have hc1 : (SBool.cmp .eq .W64 (.reg .r14) (.load 0 8 8)).eval env = false := hc.1
    rw [hcond] at hc1
    have hne : t + 1 ≠ cl.stop := of_decide_eq_false hc1
    obtain ⟨hsp', hsv', hD', hdf', hmem⟩ := common st' hm'
    refine .done _ (.inl ⟨by omega, ?_, hsp', (hm'.regs _ _ N0r14).trans he.r14,
      (hm'.regs _ _ N0bx).trans he.rbx, hsv', hmem ▸ hstop, hD', hdf', by omega, by omega⟩)
    rw [offsets.1]
    exact hpc'

/-- **A task**: from the task loop's head at task `t`, the next task's head or the epilogue, or a
stop entry. -/
theorem task_step (hp : Placed code k) (hpi : ProductsIntoSpec Spi) (hmc : MemcpySpec Sm)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} {st : MachineState}
    (hl : LoopAt k S y (vals cur y) cl m t st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ Next k S y (vals cur y) cl m t st') st := by
  have ht := hl.ht.2
  refine (head_call hp hx hl).bind fun st4 h4 ↦ ?_
  rcases h4 with hs | hc
  · exact .done _ (.inl hs)
  refine (pi_call hpi hx hl hc).bind fun st5 h5 ↦ ?_
  rcases h5 with hs | hr
  · exact .done _ (.inl hs)
  have hk5 : Kept m.dmem st5.data.dmem := fun q hq ↦ hr.mid.2 q (hl.done.2 q hq)
  have hd5 : ∀ q, ¬ scratch m S q → ¬ y.Dst q → st5.data.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 ↦ (hr.mid.1 q fun hq ↦ hq.elim (fun hL ↦ h1 (hx.low_scratch hL))
      fun hc ↦ h2 (hx.chunk_dst hc)).trans (hl.done.get? (fits hx.len4) hx.inv.2.2.1 h1 h2)
  refine (copy1 hp hmc hx ht hr hk5 hd5).bind fun st6 h6 ↦ ?_
  rcases h6 with hs | ⟨hpc6, hs6⟩
  · exact .done _ (.inl hs)
  obtain ⟨d6, pc6⟩ := st6
  simp only at hpc6
  subst hpc6
  refine (copy_mid hp hx ht hk5 hs6).bind fun st7 ⟨hpc7, hs7, hax7⟩ ↦ ?_
  obtain ⟨d7, pc7⟩ := st7
  simp only at hpc7
  subst hpc7
  refine (copy_tail hp hmc hx ht hk5 hd5 hs7 hax7).bind fun st8 ⟨hpc8, he8⟩ ↦ ?_
  obtain ⟨d8, pc8⟩ := st8
  simp only at hpc8
  subst hpc8
  exact (next_step hp hx hl hr.mid hr.stage he8).mono fun _ h ↦ .inr h

end

end ProverAsm.Bus.X64.Products.NextLevelTramp
