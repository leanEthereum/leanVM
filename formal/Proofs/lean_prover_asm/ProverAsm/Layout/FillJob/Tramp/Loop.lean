module

public import ProverAsm.Layout.FillJob.Tramp.Mid

/-!
# The fills' trampolines: the column loop and the task loop

- `c755_step`, `c761_step`: from a column's end, or its head, to the next column's head, the next task's head or
  the epilogue (`ColNext`); an empty window is passed, a window of the height gets the column copied;
- `cols_step`: the column loop, to the next task's head or the epilogue (`TaskNext`);
- `tasks_step`: from a task's head, through the claim's tasks, to the epilogue or a stop (`Done`);
- `c814_exit`: the epilogue returns with the memory facts and the claim's rows in the windows.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout

public section

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- After column `c` of task `t`: the next column's head, the next task's head or the epilogue. -/
def ColNext (k : Nat) (O : Offs) (x : Ctx) (t c : Nat) (st : MachineState) : Prop :=
  (c + 1 < O.nCols ∧ ∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c761 O) (P761 O x) g st ∧ tk g = t ∧ col g = c + 1) ∨
    (∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c47 O) (P47 O x) g st ∧ tk g = t + 1) ∨
    ∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c814 O) (P814 x) g st

/-- After task `t`: the next task's head or the epilogue. -/
def TaskNext (k : Nat) (O : Offs) (x : Ctx) (t : Nat) (st : MachineState) : Prop :=
  (∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c47 O) (P47 O x) g st ∧ tk g = t + 1) ∨
    ∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c814 O) (P814 x) g st

/-- The epilogue, or a stop. -/
def Done (k : Nat) (O : Offs) (x : Ctx) (st : MachineState) : Prop :=
  (∃ g, At2 k x.m0 O.fsz (x.Out O) NoH (c814 O) (P814 x) g st) ∨ AtStop st

/-- **Leaving a column**, done through it, by the walk's three leaves (the claim's last task's last column, the
last column, another column). -/
theorem Ok.leave (hx : Ok O x) (hb : BufOk O) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st)
    (hc : ColAt O x A g st.data) {st' : MachineState} {S S1 : SState}
    (hcT : cT.eval (A.envAt k g st.data) = decide (tk g + 1 = x.cl.stop))
    (hcC : (cC O).eval (A.envAt k g st.data) = decide (col g + 1 = O.nCols))
    (h1 : (cT.eval (A.envAt k g st.data) = true ∧ (cC O).eval (A.envAt k g st.data) = true) →
      Match (A.envAt k g st.data) S st'.data ∧ st'.pc = Host.addrOf (k + O.i814) ∧
        edgeOk2 [] A (c814 O) 7 S (limB O) = true)
    (h2 : (cT.eval (A.envAt k g st.data) = false ∧ (cC O).eval (A.envAt k g st.data) = true) →
      Match (A.envAt k g st.data) S st'.data ∧ st'.pc = Host.addrOf (k + O.i47) ∧
        edgeOk2 σN A (c47 O) 7 S (limB O) = true)
    (h3 : (cC O).eval (A.envAt k g st.data) = false →
      Match (A.envAt k g st.data) S1 st'.data ∧ st'.pc = Host.addrOf (k + O.i761) ∧
        edgeOk2 σC A (c761 O) 7 S1 (limB O) = true) :
    ColNext k O x (tk g) (col g) st' := by
  have hcol := hc.C.1
  have hts := hc.T.2.1
  by_cases hl : col g + 1 = O.nCols
  · have eC : (cC O).eval (A.envAt k g st.data) = true := by rw [hcC]; exact decide_eq_true hl
    by_cases he : tk g + 1 = x.cl.stop
    · have eT : cT.eval (A.envAt k g st.data) = true := by rw [hcT]; exact decide_eq_true he
      obtain ⟨hm, hpc, hok⟩ := h1 ⟨eT, eC⟩
      exact .inr (.inr ⟨_, hx.toExit hb hA hc hm hpc hok hl he⟩)
    · have eT : cT.eval (A.envAt k g st.data) = false := by rw [hcT]; exact decide_eq_false he
      obtain ⟨hm, hpc, hok⟩ := h2 ⟨eT, eC⟩
      exact .inr (.inl ⟨_, hx.taskAdv hb hA hc hm hpc hok hl (by unfold tk at *; omega)⟩)
  · have eC : (cC O).eval (A.envAt k g st.data) = false := by rw [hcC]; exact decide_eq_false hl
    obtain ⟨hm, hpc, hok⟩ := h3 eC
    obtain ⟨h, ht, hcl⟩ := hx.colAdv hb hA hc hm hpc hok (by unfold col at *; omega)
    exact .inl ⟨by unfold col at *; omega, _, h, ht, hcl⟩

/-- **From a column's end.** -/
theorem c755_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c755 O) (P755 O x) g st) :
    Eventually (step1 Host.exe) (ColNext k O x (tk g) (col g)) st := by
  obtain ⟨hR, hT, hC, hM, hW, hBuf⟩ := hA.p
  have hc : ColAt O x (c755 O) g st.data := ⟨rfl, rfl, hR, hT, hC, hM, hW, hBuf⟩
  obtain ⟨S0, S1, hrun, ho1, ho2, ho3⟩ := hw.w755
  have hcT := hx.lastTask hR hT (env := (c755 O).envAt k g st.data) rfl
  have hcC := hx.lastCol hb hC (env := (c755 O).envAt k g st.data) rfl
  refine At2.walk hp hA hrun ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (hx.leave hb hA hc (S := S0) (S1 := S1) hcT hcC (fun _ ↦ ⟨hm, hpc, ho1⟩)
      (fun h ↦ absurd hcs.1 (by simp [h.1])) (fun h ↦ absurd hcs.2.1 (by simp [h])))
  · exact .done _ (hx.leave hb hA hc (S := S0) (S1 := S1) hcT hcC (fun h ↦ absurd hcs.1 (by simp [h.1]))
      (fun _ ↦ ⟨hm, hpc, ho2⟩) (fun h ↦ absurd hcs.2.1 (by simp [h])))
  · exact .done _ (hx.leave hb hA hc (S := S0) (S1 := S1) hcT hcC (fun h ↦ absurd hcs.1 (by simp [h.2]))
      (fun h ↦ absurd hcs.1 (by simp [h.2])) (fun _ ↦ ⟨hm, hpc, ho3⟩))

/-- **From a column's head**: an empty window passed, else the column copied. -/
theorem c761_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) (hspec : MemcpySpec x.Sm) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c761 O) (P761 O x) g st) :
    Eventually (step1 Host.exe) (ColNext k O x (tk g) (col g)) st := by
  obtain ⟨hR, hT, hC, hM, hW, hBuf⟩ := hA.p
  have hreg := regions_rsC (c := c761 O) rfl hR hC.2.1
  have hd : ∀ q ∈ (c761 O).dirty, q = (0, 0, O.fsz) := fun q hq ↦ by simpa [c761, base] using hq
  obtain ⟨hcw, -⟩ := hx.colLoads hA hC.1 hreg hd
  obtain ⟨S0, S1, S2, hrun, ho1, ho2, ho3, hchk⟩ := hw.w761
  have skip : cW.eval ((c761 O).envAt k g st.data) = true → ColAt O x (c761 O) g st.data := fun h ↦ by
    rw [hcw] at h
    exact ⟨rfl, rfl, hR, hT, hC, hM, winOk_skip hW (of_decide_eq_true h), hBuf⟩
  have hcT := hx.lastTask hR hT (env := (c761 O).envAt k g st.data) rfl
  have hcC := hx.lastCol hb hC (env := (c761 O).envAt k g st.data) rfl
  refine At2.walk hp hA hrun ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (hx.leave hb hA (skip hcs.2.2.1) (S := S0) (S1 := S1) hcT hcC (fun _ ↦ ⟨hm, hpc, ho1⟩)
      (fun h ↦ absurd hcs.1 (by simp [h.1])) (fun h ↦ absurd hcs.2.1 (by simp [h])))
  · exact .done _ (hx.leave hb hA (skip hcs.2.2.1) (S := S0) (S1 := S1) hcT hcC
      (fun h ↦ absurd hcs.1 (by simp [h.1])) (fun _ ↦ ⟨hm, hpc, ho2⟩)
      (fun h ↦ absurd hcs.2.1 (by simp [h])))
  · exact .done _ (hx.leave hb hA (skip hcs.2.1) (S := S0) (S1 := S1) hcT hcC
      (fun h ↦ absurd hcs.1 (by simp [h.2])) (fun h ↦ absurd hcs.1 (by simp [h.2]))
      (fun _ ↦ ⟨hm, hpc, ho3⟩))
  · refine (c761_copy hb hx hspec hA hm hpc hcs.1 hchk).bind fun st2 ⟨g2, h2, t2, c2⟩ ↦ ?_
    refine (c786_step hp hw hb hx h2).bind fun st3 ⟨g3, h3, t3, c3⟩ ↦ ?_
    refine (c745_step hp hw hb hx hspec h3).bind fun st4 ⟨g4, h4, t4, c4⟩ ↦ ?_
    have := c755_step hp hw hb hx h4
    rwa [t4, c4, t3, c3, t2, c2] at this

/-- **The column loop**: from a column's head to the next task's head or the epilogue. -/
theorem cols_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) (hspec : MemcpySpec x.Sm) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState},
      At2 k x.m0 O.fsz (x.Out O) NoH (c761 O) (P761 O x) g st → O.nCols - col g = n →
      Eventually (step1 Host.exe) (TaskNext k O x (tk g)) st := by
  intro n
  induction n with
  | zero =>
    intro g st hA hn
    have := hA.p.2.2.1.1
    unfold col at *; omega
  | succ n ih =>
    intro g st hA hn
    refine (c761_step hp hw hb hx hspec hA).bind fun st' h ↦ ?_
    rcases h with ⟨_, g', h', ht, hc⟩ | h | h
    · have := ih h' (by rw [hc]; omega)
      rwa [ht] at this
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

/-- The block piece's contract and its frame, for `c67_step`. -/
structure PieceHyp (O : Offs) (x : Ctx) (k : Nat) : Prop where
  pre : ∃ (fs bo : Nat) (keep : List (Nat × Nat)) (regs : List Reg64)
    (FA : FillEnv → FillArgs → Nat → MachineData → Prop), PieceOk O fs bo ∧
      (∀ o ∈ frameOffs O, ∃ e ∈ keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2) ∧
      (O.woRbx = true → .rbx ∈ regs) ∧ (∀ t m, StdFrame O x t m → FA x.y x.a t m) ∧
      FillBlockSpec x.rt x.Sb x.kind k O.hd O.tl fs bo keep regs FA

/-- **The task loop**: from a task's head through the claim's tasks, to the epilogue or a stop. -/
theorem tasks_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hcr : CutRegs O) (hx : Ok O x) (hspec : MemcpySpec x.Sm) (hpc : PieceHyp O x k) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState},
      At2 k x.m0 O.fsz (x.Out O) NoH (c47 O) (P47 O x) g st → x.cl.stop - tk g = n →
      Eventually (step1 Host.exe) (Done k O x) st := by
  obtain ⟨fs, bo, keep, regs, FA, hpo, hkeep, hrbx, hFA, hbs⟩ := hpc.pre
  intro n
  induction n with
  | zero =>
    intro g st hA hn
    have := hA.p.2.1.2.1
    unfold tk at *; omega
  | succ n ih =>
    intro g st hA hn
    refine (c47_step hp hw hb hx hspec hA).bind fun st1 ⟨g1, h1, e1⟩ ↦ ?_
    refine (c63_step hp hw hb hx h1).bind fun st2 ⟨g2, h2, e2⟩ ↦ ?_
    refine (c67_step hx hpo hcr hkeep hrbx hFA hbs h2).bind fun st3 h3 ↦ ?_
    rcases h3 with h3 | h3
    · refine (c730_step hp hw hb hx h3).bind fun st4 ⟨g4, h4, e4, c4⟩ ↦ ?_
      refine (cols_step hp hw hb hx hspec _ h4 rfl).bind fun st5 h5 ↦ ?_
      rcases h5 with ⟨g5, h5, e5⟩ | h5
      · refine ih h5 ?_
        have : tk g4 = tk g := by simp only [tk, e4, e2, e1]
        omega
      · exact .done _ (.inl h5)
    · exact .done _ (.inr h3)

/-- **The epilogue returns**: memory as at the entry but on the claim's scratch stack, in the outer memory and where
there was no data memory; the memory facts and the claim's rows in the windows. -/
theorem c814_exit {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hx : Ok O x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c814 O) (P814 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st'.data ∧
      SameOutside x.m0.dmem st'.data.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Out O q ∨ Unm x.m0 q) ∧
      MemOk x st'.data ∧ WinOk x x.cl.stop 0 0 st'.data.dmem) st := by
  obtain ⟨hM, hW⟩ := hA.p
  obtain ⟨S, hrun, hok⟩ := hw.w814
  have h17 : g 17 = x.fr O := by
    have e := hA.fixed.base
    rw [Ctx.fr, Ctx.rsp0, ← e, BitVec.add_sub_cancel]
  have h0 : ((c814 O).envAt k g st.data).regions[0]? = some (x.fr O, O.fsz + 8) := by
    show ((c814 O).regions g)[0]? = _
    rw [show (c814 O).regions g = ((c814 O).rs.map fun r ↦ (g r.1, r.2)) from rfl,
      show (c814 O).rs = rsT O from rfl]
    simp only [rsT, List.map_cons, List.getElem?_cons_zero, h17]
  refine At2.walk hp hA hrun ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hso := hm.sameOutside_within hA.wf (lim := []) (by simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2)
  have hk := hm.kept_ro hA.wf
  have none : ∀ a, InLim ((c814 O).envAt k g st.data) [] a → False := fun a ⟨q, hq, _⟩ ↦ by cases hq
  refine .done _ ⟨h1, h2, h3, h4.mono ?_, hM.frame hx hk hso (fun a h ↦ (none a h).elim) (hm.df.trans hM.df),
    hW.frame hso (fun a h ↦ (none a h).elim) hx.layout⟩
  rintro q (h | h | h | h)
  · -- the frame's bytes below the return address
    rw [List.append_nil] at h
    have h' : InLim ((c814 O).envAt k g st.data) [(0, 0, O.fsz)] q := h
    obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := h'
    rw [List.mem_singleton] at hr
    subst hr
    simp only at hb h1 h2
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have := hx.lo_le_fr; have := hx.fr_toNat; have := hx.big; have : x.S ≤ x.rsp0.toNat := hx.stack.1
    exact .inl (hx.scratchOf (by omega) (by omega))
  · exact h.elim
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **A claim of the trampoline**: from the entry, the return (`c814_exit`'s facts) or a stop. -/
theorem claim_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (ho : OffsOk O) (hb : BufOk O) (hcr : CutRegs O) (hx : Ok O x) (hspec : MemcpySpec x.Sm)
    (hpc : PieceHyp O x k) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st.data ∧
      SameOutside x.m0.dmem st.data.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Out O q ∨ Unm x.m0 q) ∧
      MemOk x st.data ∧ WinOk x x.cl.stop 0 0 st.data.dmem) ∨ AtStop st) ⟨x.m0, Host.addrOf k⟩ := by
  refine (entry_step hp hw ho hx).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (tasks_step hp hw hb hcr hx hspec hpc _ hA rfl).bind fun st' h ↦ ?_
  rcases h with ⟨g', h⟩ | h
  · exact (c814_exit hp hw hx h).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h)

end

end

end ProverAsm.Contract.Layout.FillTramp
