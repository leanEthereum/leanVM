module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Entry

/-!
# A slot trampoline's head: the worker's chunk, the slot taken

After `__tls_get_addr` (`entry_run`), `b1_run`: `b1` reads the thread's `WORKER_ID` (the claim's
worker) and the view, finds the worker's chunk not empty and goes on to `b2`, RAX the worker.
`b23_run`: in `env2` (the frame, the environment's words, the view, the closures' word and the
worker's slot), `b2` finds the claim's range not empty and `b3` takes the slot (its values in the
`ymm`s, its tag in R13, the tag word cleared); the tag's low bit picks `b4` (a value) or `b7`
(none).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus LeanVM.Parameters

@[expose] public section

/-- The regions from `b2` on: the frame, the environment's two words, the view, the closures' word,
the worker's slot. -/
def regs2 (n : Nat) (m : MachineData) (y : SlotView) (w : Nat) : List (BitVec 64 × Nat) :=
  [(fb n m, fr n + 8), (y.data, 16), (y.v, 24), (y.rc, 8), (y.slot w, 8 + 32 * n)]

/-- The environment from `b2` on, of the machine state `st` at `b2`. -/
abbrev env2 (n : Nat) (m : MachineData) (y : SlotView) (w : Nat) (st : MachineData) (ret : BitVec 64) :
    Env :=
  { Env.ofMachine st (regs2 n m y w) (fun _ ↦ 0) ret with roRegions := [1, 2, 3] }

end

public section

section
variable [Kraken.Labels] {n S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}

/-- The view's words after `__tls_get_addr` are in place. -/
theorem Ctx.word_dT (hx : Ctx n S S' y cell tasks P inputs W σ c m) {dT : DataMem}
    (hT : MemOk n S σ m dT) {a : BitVec 64} {v : Nat} (hw : (a, v) ∈ y.words) : WordAt dT a 8 v :=
  (hx.inv.1 _ hw).1.of_agree fun _ hi ↦ hx.JS_dT hT (word_JS hw hi)

/-- The thread's `WORKER_ID` after `__tls_get_addr` is the claim's worker. -/
theorem Ctx.cell_dT (hx : Ctx n S S' y cell tasks P inputs W σ c m) {dT : DataMem}
    (hT : MemOk n S σ m dT) : WordAt dT cell 8 c.worker :=
  hx.cw.of_agree fun _ hi ↦ hx.JS_dT hT (.inl (.inr (.inr (.inr (inRange_self_add hi (by decide))))))

/-- The bytes of consecutive words of the view are job bytes. -/
theorem words_JS {a : BitVec 64} {k : Nat}
    (h : ∀ j < k, ∃ v, (a + BitVec.ofNat 64 (8 * j), v) ∈ y.words) {i : Nat} (hi : i < 8 * k) :
    JS y cell inputs W (a + BitVec.ofNat 64 i) := by
  obtain ⟨v, hv⟩ := h (i / 8) (by omega)
  have := word_JS (cell := cell) (inputs := inputs) (W := W) hv (i := i % 8) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this

/-- The bytes of consecutive words of the view are no slot's. -/
theorem Ctx.words_notSlots (hx : Ctx n S S' y cell tasks P inputs W σ c m) {a : BitVec 64} {k : Nat}
    (h : ∀ j < k, ∃ v, (a + BitVec.ofNat 64 (8 * j), v) ∈ y.words) {i : Nat} (hi : i < 8 * k) :
    ¬ y.Slots (a + BitVec.ofNat 64 i) := by
  obtain ⟨v, hv⟩ := h (i / 8) (by omega)
  have := (hx.inv.1 _ hv).2.2 (i % 8) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this

omit [Kraken.Labels] in
theorem data_words {y : SlotView} : ∀ j < 2, ∃ v, (y.data + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
  interval_cases j
  · exact ⟨y.v.toNat, by simp [SlotView.words]⟩
  · exact ⟨y.rc.toNat, by simp [SlotView.words, off]⟩

omit [Kraken.Labels] in
theorem v_words {y : SlotView} : ∀ j < 3, ∃ v, (y.v + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
  interval_cases j
  · exact ⟨y.slots.toNat, by simp [SlotView.words]⟩
  · exact ⟨1, by simp [SlotView.words, off]⟩
  · exact ⟨y.T, by simp [SlotView.words, off]⟩

omit [Kraken.Labels] in
theorem rc_words {y : SlotView} : ∀ j < 1, ∃ v, (y.rc + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
  interval_cases j
  exact ⟨y.env.toNat, by simp [SlotView.words]⟩

/-- A load of a word of `d`. -/
theorem load_of_wordAt {E : Env} {r o : Nat} {a x : BitVec 64} (hb : E.base r = a)
    (hw : WordAt E.mem0 (a + BitVec.ofNat 64 o) 8 x.toNat) : E.load r o 8 = x := by
  rw [load_eq_wordOf, hb]; exact ofNat_wordOf hw

/-- **`env2` is well formed** at a memory that keeps the entry's mapped memory and its job bytes. -/
theorem Ctx.env2_wf (hx : Ctx n S S' y cell tasks P inputs W σ c m)
    {st : MachineData} (hk : KeptOff σ.own m.dmem st.dmem)
    (hJ : ∀ p, JS y cell inputs W p → st.dmem.get? p = m.dmem.get? p) (ret : BitVec 64) :
    (env2 n m y c.worker st ret).WFRo := by
  have hmJ : ∀ {a : BitVec 64} {k : Nat}, (∀ i < k, JS y cell inputs W (a + BitVec.ofNat 64 i)) →
      Mapped st.dmem a k := fun h i hi ↦ by rw [hJ _ (h i hi)]; exact hx.JS_mapped (h i hi)
  have Jd : ∀ i < 16, JS y cell inputs W (y.data + BitVec.ofNat 64 i) := fun i hi ↦ words_JS data_words hi
  have Jv : ∀ i < 24, JS y cell inputs W (y.v + BitVec.ofNat 64 i) := fun i hi ↦ words_JS v_words hi
  have Jr : ∀ i < 8, JS y cell inputs W (y.rc + BitVec.ofNat 64 i) := fun i hi ↦ words_JS rc_words hi
  have Js : ∀ i < 8 + 32 * n, JS y cell inputs W (y.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    hx.slotB_JS (hx.slotB_add hi)
  have hrcNW : y.rc.toNat + 8 ≤ 2 ^ 64 := (hx.inv.1 (y.rc, y.env.toNat) (by simp [SlotView.words])).2.1
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (hx.frame_off hi) (hx.frame_mapped i hi), hx.frame_noWrap⟩,
    ⟨hmJ Jd, hx.inv.2.2.2.2.2.2.1⟩, ⟨hmJ Jv, hx.inv.2.2.2.2.2.2.2⟩, ⟨hmJ Jr, hrcNW⟩,
    ⟨hmJ Js, hx.slot_lt⟩, trivial⟩ ?_
  intro r r' b b' k k' hro hne h1 h2
  have hr' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
  have hr : r = 0 ∨ r = 4 := by
    have : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
    omega
  have hs1 : ∀ i < 8 * 2, ¬ y.Slots (y.data + BitVec.ofNat 64 i) := fun _ hi ↦ hx.words_notSlots data_words hi
  have hs2 : ∀ i < 8 * 3, ¬ y.Slots (y.v + BitVec.ofNat 64 i) := fun _ hi ↦ hx.words_notSlots v_words hi
  have hs3 : ∀ i < 8 * 1, ¬ y.Slots (y.rc + BitVec.ofNat 64 i) := fun _ hi ↦ hx.words_notSlots rc_words hi
  rcases hr with rfl | rfl <;> interval_cases r' <;>
    simp only [Env.ofMachine_regions, regs2, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  · exact absurd rfl hne
  · exact hx.frame_apart (by decide) Jd
  · exact hx.frame_apart (by decide) Jv
  · exact hx.frame_apart (by decide) Jr
  · exact hx.frame_apart (by omega) Js
  · exact apart_symm (hx.frame_apart (by omega) Js)
  · exact hx.slot_apart (by decide) hs1
  · exact hx.slot_apart (by decide) hs2
  · exact hx.slot_apart (by decide) hs3
  · exact absurd rfl hne

/-- `b2`'s slot address in `env2`: the worker's slot. -/
theorem Ctx.env2_sa {tc : TrampCode} (hx : Ctx n S S' y cell tasks P inputs W σ c m) {st : MachineData}
    (hT : MemOk n S σ m st.dmem) (hstride : y.stride = tc.stride)
    (hrax : reg st .rax = BitVec.ofNat 64 c.worker) (ret : BitVec 64) :
    tc.sa.eval (env2 n m y c.worker st ret) = y.slot c.worker := by
  have l20 : (env2 n m y c.worker st ret).load 2 0 8 = y.slots := load_of_wordAt (a := y.v) rfl (by
    rw [BitVec.add_zero]; exact hx.word_dT hT (a := y.v) (v := y.slots.toNat) (by simp [SlotView.words]))
  rw [tc.sa_eval, l20]
  show y.slots + reg st .rax * _ = _
  rw [hrax, SlotView.slot, off, hstride, BitVec.mul_comm, ← BitVec.ofNat_mul]

/-- The closures' environment, the word at the closures' word, in `env2`. -/
theorem Ctx.env2_env (hx : Ctx n S S' y cell tasks P inputs W σ c m) {st : MachineData}
    (hT : MemOk n S σ m st.dmem) (ret : BitVec 64) :
    (env2 n m y c.worker st ret).load 3 0 8 = y.env := load_of_wordAt (a := y.rc) rfl (by
  rw [BitVec.add_zero]; exact hx.word_dT hT (a := y.rc) (v := y.env.toNat) (by simp [SlotView.words]))

end

section
variable [Host] {tc : TrampCode} {k : Nat}

/-- **`b1`**: from `b1` after `__tls_get_addr`, the worker's chunk is not empty; at `b2`, RAX the
worker, memory unchanged. -/
theorem b1_run (hp : Placed tc.code k) {S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
    {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
    (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64)
    {tb : BitVec 64} (hcell : tb + addrOf dtpoff = cell) {st : MachineState}
    (hT : MemOk (3 * tc.m3) S σ m st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + tc.o 1)) (hsp : rspOf st.data = fb (3 * tc.m3) m + 8#64)
    (hr12 : reg st.data .r12 = y.v) (hrax : reg st.data .rax = tb) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + tc.o 2) ∧
      st1.data.dmem = st.data.dmem ∧ rspOf st1.data = fb (3 * tc.m3) m + 8#64 ∧
      reg st1.data .r12 = y.v ∧ reg st1.data .rax = BitVec.ofNat 64 c.worker ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st1.data r = reg st.data r) ∧
      st1.data.df = st.data.df) st := by
  let n := 3 * tc.m3
  let E : Env := { Env.ofMachine st.data [(fb n m, fr n + 8), (y.v, 24), (cell, 8)] (fun _ ↦ 0) 0 with
    roRegions := [1, 2] }
  have hJT : ∀ p, JS y cell inputs W p → st.data.dmem.get? p = m.dmem.get? p := fun p hp ↦ hx.JS_dT hT hp
  have Jv : ∀ i < 24, JS y cell inputs W (y.v + BitVec.ofNat 64 i) := fun i hi ↦ words_JS v_words hi
  have Jc : ∀ i < 8, JS y cell inputs W (cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inr (.inr (inRange_self_add hi (by decide)))))
  have hmJ : ∀ {a : BitVec 64} {k : Nat}, (∀ i < k, JS y cell inputs W (a + BitVec.ofNat 64 i)) →
      Mapped st.data.dmem a k := fun h i hi ↦ by rw [hJT _ (h i hi)]; exact hx.JS_mapped (h i hi)
  have hwf : E.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hT.kept _ (hx.frame_off hi) (hx.frame_mapped i hi), hx.frame_noWrap⟩,
      ⟨hmJ Jv, hx.inv.2.2.2.2.2.2.2⟩, ⟨hmJ Jc, hcellNW⟩, trivial⟩ ?_
    intro r r' b b' k k' hro hne h1 h2
    have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr : r = 0 := by
      have : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    subst hr
    interval_cases r' <;>
      simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact absurd rfl hne
    · exact hx.frame_apart (by decide) Jv
    · exact hx.frame_apart (by decide) Jc
  have hw : ∀ {a : BitVec 64} {v : Nat}, (a, v) ∈ y.words → WordAt E.mem0 a 8 v := fun h ↦
    hx.word_dT hT h
  have hT64 : y.T < 2 ^ 64 := by
    have := hx.slots_lt
    have : y.T ≤ y.stride * y.T := Nat.le_mul_of_pos_left _ (by have := hx.stride; omega)
    omega
  have hw64 : c.worker < 2 ^ 64 := by have := hx.claim.2.2; omega
  have l18 : E.load 1 8 8 = 1#64 :=
    load_of_wordAt (a := y.v) rfl (hw (a := off y.v 8) (v := 1) (by simp [SlotView.words]))
  have l116 : E.load 1 16 8 = BitVec.ofNat 64 y.T := load_of_wordAt (a := y.v) rfl (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT64]
    exact hw (a := off y.v 16) (v := y.T) (by simp [SlotView.words]))
  have l20 : E.load 2 0 8 = BitVec.ofNat 64 c.worker := load_of_wordAt (a := cell) rfl (by
    rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]; exact hx.cell_dT hT)
  have hm : Match E (b1S n) st.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf st.data = fb n m + BitVec.ofInt 64 8; rw [hsp]; rfl,
        by show reg st.data .r12 = y.v + BitVec.ofInt 64 0; rw [hr12]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial
      ⟨by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show reg st.data .rax + addrOf dtpoff = cell + BitVec.ofInt 64 0
        rw [hrax, hcell]; exact (BitVec.add_zero _).symm, trivial⟩
  refine exec_at_ro (blk_at hp (i := 1) (by decide)) tc.r1 hwf (fun _ h ↦ by cases h) hpc hm
    fun st1 hm1 hpc1 ↦ .done _ ?_
  obtain ⟨hc1, hrax1, hrsp1, hr121, hkeep, hmem⟩ := tc.f1
  have hreg : ∀ r v, (tc.s 1).reg r = some v → reg st1.data r = v.eval E := fun r v h ↦ hm1.regs r v h
  have hc : tc.c1.eval E = false := by
    rw [hc1]
    simp only [SBool.eval, Sym.eval, minS, remS, prodS, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      l18, l116, l20]
    rw [show BitVec.ult (BitVec.ofNat 64 y.T - BitVec.ofNat 64 c.worker * 1#64) 1#64 = false by
      simp only [BitVec.ult, BitVec.mul_one, decide_eq_false_iff_not, BitVec.toNat_sub,
        BitVec.toNat_ofNat]
      have := hx.claim.2.2
      omega]
    simp only [Bool.not_false, ↓reduceIte]
    decide
  refine ⟨by rw [pc_cond_false hpc1 hc, Nat.add_assoc, tc.next 1 (by simp)],
    hm1.dmem_eq_ro hwf hmem, ?_, ?_, ?_, fun r hr ↦ reg_of_keepsAll hreg hkeep hr, hm1.df⟩
  · show reg st1.data .rsp = _
    rw [hreg _ _ hrsp1]; rfl
  · rw [hreg _ _ hr121]; exact BitVec.add_zero _
  · rw [hreg _ _ hrax1]
    simp only [prodS, Sym.eval, BinOp.apply, low_W64, ext_W64, l18, l20, BitVec.mul_one]

/-- **`b2` and `b3`**: from `b2`, in `env2`, the claim's range is not empty and the slot is taken;
the tag's low bit picks `b4` (set) or `b7` (clear). -/
theorem b23_run (hp : Placed tc.code k) {S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
    {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
    (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m) (hstride : y.stride = tc.stride)
    {st : MachineState} (hT : MemOk (3 * tc.m3) S σ m st.data.dmem) (ret : BitVec 64)
    (hpc : st.pc = Host.addrOf (k + tc.o 2)) (hsp : rspOf st.data = fb (3 * tc.m3) m + 8#64)
    (hr12 : reg st.data .r12 = y.v) (hr14 : reg st.data .r14 = y.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 c.worker)
    (hbx : (reg st.data .rbx).toNat = c.stop) (hr15 : (reg st.data .r15).toNat = c.start) :
    Eventually (step1 Host.exe) (fun st3 ↦ Match (env2 (3 * tc.m3) m y c.worker st.data ret) (tc.s 3) st3.data ∧
      st3.pc = (if wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 1 then Host.addrOf (k + tc.o 4)
        else Host.addrOf (k + tc.o 7))) st := by
  let n := 3 * tc.m3
  let E := env2 n m y c.worker st.data ret
  have hJT : ∀ p, JS y cell inputs W p → st.data.dmem.get? p = m.dmem.get? p := fun p hp ↦ hx.JS_dT hT hp
  have hwf : E.WFRo := hx.env2_wf hT.kept hJT ret
  have hw : ∀ {a : BitVec 64} {v : Nat}, (a, v) ∈ y.words → WordAt E.mem0 a 8 v := fun h ↦
    hx.word_dT hT h
  have l18 : E.load 1 8 8 = y.rc :=
    load_of_wordAt (a := y.data) rfl (hw (a := off y.data 8) (v := y.rc.toNat) (by simp [SlotView.words]))
  have hsa : tc.sa.eval E = y.slot c.worker := hx.env2_sa hT hstride hrax ret
  have hm : Match E (b2S n tc.sa) st.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf st.data = fb n m + BitVec.ofInt 64 8; rw [hsp]; rfl,
        by show reg st.data .r14 = y.data + BitVec.ofInt 64 0; rw [hr14]; exact (BitVec.add_zero _).symm,
        by show reg st.data .r12 = y.v + BitVec.ofInt 64 0; rw [hr12]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial
      ⟨by show E.load 1 8 8 = y.rc + BitVec.ofInt 64 0; rw [l18]; exact (BitVec.add_zero _).symm,
        by show tc.sa.eval E = y.slot c.worker + BitVec.ofInt 64 0; rw [hsa]; exact (BitVec.add_zero _).symm,
        trivial⟩
  refine exec_at_ro (blk_at hp (i := 2) (by decide)) tc.r2 hwf (fun _ h ↦ by cases h) hpc hm
    fun st2 hm2 hpc2 ↦ ?_
  have hc2 : (SBool.not (.cmp .ult .W64 (.reg .r15) (.reg .rbx))).eval E = false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (!(BitVec.ult (reg st.data .r15) (reg st.data .rbx))) = false
    simp only [BitVec.ult, hr15, hbx, hx.claim.1, decide_true, Bool.not_true]
  have hpc2' := pc_cond_false hpc2 hc2
  rw [Nat.add_assoc, tc.next 2 (by simp)] at hpc2'
  refine exec_at_ro (blk_at hp (i := 3) (by decide)) tc.r3 hwf (fun _ h ↦ by cases h) hpc2' hm2
    fun st3 hm3 hpc3 ↦ .done _ ⟨hm3, ?_⟩
  have hc3 : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 4 0 8) (.lit 1)) (.lit 0)).eval E =
      decide (wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]
    rw [load_eq_wordOf, show E.base 4 = y.slot c.worker from rfl, BitVec.add_zero]
    simp only [low, ext, Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 by norm_num, Nat.and_one_is_mod]
    show wordOf st.data.dmem (y.slot c.worker) 8 % 2 ^ 64 % 2 ^ 8 % 2 % 2 ^ 64 % 2 ^ 8 = 0 % 2 ^ 64 % 2 ^ 8 ↔ _
    omega
  simp only [PcOk, hc3] at hpc3
  rw [hpc3]
  by_cases ht : wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 1
  · simp only [ht, ↓reduceIte, show ¬ (1 = 0) by decide, decide_false, Bool.false_eq_true]
    rw [Nat.add_assoc, tc.next 3 (by simp)]
  · simp only [show wordOf st.data.dmem (y.slot c.worker) 8 % 2 = 0 by omega, decide_true,
      ↓reduceIte, show ¬ ((0 : Nat) = 1) by decide]
    rw [hp.label tc.l3_at]

end

end

end ProverAsm.Bus.X64.Products.Tramp
