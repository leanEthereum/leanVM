module

public import ProverAsm.Runtime.OpenSat
public import ProverAsm.Heavy

/-!
# A dispatch site's window: `QuietOpen` from the check

`quietOpen_of`: the check (`Open.check`) accepts the site's code from the instruction after the opening on, so the contract's `QuietOpen` holds, whatever the other threads do.

- A state of the site is `Pos r`: at a directive in a state that the check accepts within `n` directives, or at `syscall`'s entry in the futex wake, or at `drain`'s call. The number `r` is
  the bound: the rounds of the loop that are left, then `n`.
- `plain_ok`, `sys_ok`, `drain_ok`: each instruction of the window uses the bytes that `QuietOpen` allows, and leads to a state with a smaller bound.
- `Pos.others`: what the other threads do (`OthersOpen`) keeps the state and its bound.
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Quiet (Frag allAcc_imp instr_ok run1)

@[expose] public section

/-- The rounds that are left. -/
def bud (T t : Nat) : Ph → Nat
  | .pre => T + 1
  | .loop => T - t
  | .round => T - t + 1
  | .post => 0

/-- After an instruction: one of the check's next states, with no more rounds left. -/
def Next [Host] (K : Ctx) (k : Nat) (outs : List (Nat × St)) (b : Nat) (st : MachineState) : Prop :=
  ∃ y ∈ outs, ∃ t w, st.pc = Host.addrOf (k + y.1) ∧ Sat K t w y.2 st.data ∧ bud K.T t y.2.ph ≤ b

/-- One instruction's effects. -/
abbrev run [Host] (ins : Instr) (d : MachineData) (n : Nat) : Effects :=
  Directive.interp (.instr ins) d ⟨Host.addrOf n, Host.addrOf (n + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (n + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)

/-- At `drain`'s call: the callee-saved registers, the generation, the written slots and the return address are the view's. -/
structure AtDrain [Kraken.Labels] (K : Ctx) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! drainLabel
  rsp : rspOf st.data = K.F - 8#64
  rdi : reg st.data .rdi = K.p
  df : st.data.df = false
  saved : ∀ r ∈ callee, st.data.regs.get64 r = K.m.regs.get64 r
  mem : ∀ q, (∃ o ∈ K.C.wr, InRange (K.F + BitVec.ofNat 64 o) 8 q) ∨ InRange (K.F - 8#64) 8 q ∨ InRange K.p 8 q → st.data.dmem.get? q = K.m.dmem.get? q

/-- What the view `m` holds in these words. -/
structure View [Kraken.Labels] (K : Ctx) (fin : Vals) (ret : Int64) : Prop where
  gen : Bytes K.m.dmem K.p 8 (K.g0 + 1#64)
  ret : Bytes K.m.dmem (K.F - 8#64) 8 ret.toBitVec
  regs : ∀ r ∈ callee, ∀ v, fin.regs.lookup r = some v → pureS [4, 5, 7] v = true ∧ K.m.regs.get64 r = v.eval (K.E 0 1#64)
  wr : ∀ o ∈ K.C.wr, ∀ v, fin.slots.lookup o = some v → pureS [4, 5, 7] v = true ∧ Bytes K.m.dmem (K.F + BitVec.ofNat 64 o) 8 (v.eval (K.E 0 1#64))

/-- At `syscall`'s entry in a futex wake that returns to `ret`. -/
structure AtSys [Kraken.Labels] (K : Ctx) (t : Nat) (w : BitVec 64) (s : St) (ret : Int64) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "syscall"
  rsp : rspOf st.data = K.F - 8#64
  rdi : reg st.data .rdi = 202#64
  rdx : reg st.data .rdx = 129#64
  df : st.data.df = false
  ret : Bytes st.data.dmem (K.F - 8#64) 8 ret.toBitVec
  regs : ∀ x ∈ s.regs, saved.contains x.1 = true → x.1 ≠ .rsp → pureS [] x.2 = true ∧ st.data.regs.get64 x.1 = x.2.eval (K.E t w)
  mem : MemS K t w s st.data.dmem

/-- **A state of the window with the bound `r`.** -/
inductive Pos [Host] (K : Ctx) (fin : Vals) (f : List Directive) (k : Nat) (h : St) (M : Nat) : Nat → MachineState → Prop
  | drain {st : MachineState} : AtDrain K st → Pos K fin f k h M 0 st
  | at {st : MachineState} {n i t : Nat} {w : BitVec 64} {s : St} : ok K.C fin f h n (i, s) = true → n ≤ M → st.pc = Host.addrOf (k + i) →
      Sat K t w s st.data → Pos K fin f k h M (2 * (bud K.T t s.ph * (M + 1) + n) + 2) st
  | sys {st : MachineState} {n i t : Nat} {w : BitVec 64} {s : St} : ok K.C fin f h n (i, s.woke) = true → n ≤ M →
      AtSys K t w s (Host.addrOf (k + i)) st → Pos K fin f k h M (2 * (bud K.T t s.ph * (M + 1) + n) + 3) st

end

public section

/-! ## The next states -/

section
variable [Kraken.Labels] {K : Ctx} {t : Nat} {w : BitVec 64} {s : St} {d : MachineData}

theorem Sat.drop7 (h : Sat K t w s d) {w' : BitVec 64} (h32 : w'.toNat < 2 ^ 32)
    (h0 : s.ph = .loop → w' = 0#64 → WordAt d.dmem (onceAddr K.wp (t + 1)) 4 0) : Sat K t w' (s.drop [7]) d where
  regs := ⟨fun x hx ↦ by
      obtain ⟨hx, h7⟩ := List.mem_filter.1 hx
      exact ⟨(h.regs.regs x hx).1, (h.regs.regs x hx).2.trans (eval_fix7 h7)⟩,
    fun c hc ↦ by
      obtain ⟨hc, h7⟩ := Option.filter_eq_some_iff.1 (show s.zf.filter (pureB [7]) = some c from hc)
      exact ⟨(h.regs.zf c hc).1, (h.regs.zf c hc).2.trans (evalB_fix7 h7)⟩⟩
  mem := ⟨fun x hx ↦ by
      obtain ⟨a, b, c⟩ := h.mem.slots x hx
      exact ⟨a, b, by rw [← eval_fix (t := t) (w := w) a]; exact c⟩,
    ⟨h.mem.gen.1, by
      show Bytes d.dmem K.p 8 (s.gen.eval (K.E t w'))
      rw [← eval_fix (t := t) (w := w) h.mem.gen.1]
      exact h.mem.gen.2⟩, h.mem.mem, h.mem.started, h.mem.cut, h32, h0⟩
  df := h.df

/-- The next index. -/
theorem Sat.next (h : Sat K t w s d) (ht : t + 2 < K.T) : Sat K (t + 1) 1#64 s.next d where
  regs := ⟨fun x hx ↦ by
      obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 (show x ∈ onRegs [5, 7] _ (s.drop [5, 7]).regs from hx)
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨hy, h57⟩ := List.mem_filter.1 hy
      obtain ⟨p1, p2⟩ := cn_ok hv
      refine ⟨pureS_nil p1, (h.regs.regs y hy).2.trans ?_⟩
      show y.2.eval (K.E t w) = v.eval (K.E (t + 1) 1#64)
      rw [p2]
      refine (sub4_eval (vs := [5, 7]) (E := K.E (t + 1) 1#64) (E' := K.E t w) (fun _ ↦ ?_) (fun i hi h4 ↦ ?_) y.2 h57).symm
      · simp only [Sym.eval, sub_apply]
        show BitVec.ofNat 64 (t + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 t
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      · refine K.v_eq (fun h' ↦ ?_) fun h' ↦ ?_
        · rcases h' with rfl | rfl
          · exact absurd rfl h4
          · cases hi
        · subst h'; exact absurd hi nofun,
    fun _ h ↦ (by cases h)⟩
  mem := ⟨fun x hx ↦ by
      obtain ⟨a, b, c⟩ := h.mem.slots x hx
      exact ⟨a, b, by rw [← eval_fix (t := t) (w := w) a]; exact c⟩,
    ⟨h.mem.gen.1, by
      show Bytes d.dmem K.p 8 (s.gen.eval (K.E (t + 1) 1#64))
      rw [← eval_fix (t := t) (w := w) h.mem.gen.1]
      exact h.mem.gen.2⟩, h.mem.mem, fun h ↦ (by cases h), fun _ ↦ ht, by decide, fun h ↦ (by cases h)⟩
  df := h.df

/-- After the loop the index is the last one. -/
theorem Sat.post (h : Sat K t w s d) (ht : t + 2 = K.T) :
    Sat K t w { s with regs := onRegs [] (sub4 (.bin .sub .W64 (.var 2) (.lit 2))) s.regs, ph := .post, started := false, zf := none } d where
  regs := ⟨fun x hx ↦ by
      obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 (show x ∈ onRegs [] _ s.regs from hx)
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨p1, p2⟩ := cn_ok hv
      refine ⟨p1, (h.regs.regs y hy).2.trans ?_⟩
      show y.2.eval (K.E t w) = v.eval (K.E t w)
      rw [p2]
      refine (sub4_eval (vs := []) (fun _ ↦ ?_) (fun _ _ _ ↦ rfl) y.2 (h.regs.regs y hy).1).symm
      simp only [Sym.eval, sub_apply]
      show BitVec.ofNat 64 K.T - BitVec.ofNat 64 2 = BitVec.ofNat 64 t
      rw [← ht, BitVec.ofNat_add, BitVec.add_sub_cancel], fun _ h ↦ (by cases h)⟩
  mem := ⟨h.mem.slots, h.mem.gen, h.mem.mem, fun h ↦ (by cases h), fun h ↦ (by rcases h with h | h <;> cases h), h.mem.w32, fun h ↦ (by cases h)⟩
  df := h.df

theorem Sat.start (h : Sat K t w s d) (h0 : s.ph = .loop → w = 0#64) : Sat K t w { s with started := true } d where
  regs := ⟨h.regs.regs, h.regs.zf⟩
  mem := ⟨h.mem.slots, h.mem.gen, h.mem.mem, fun _ hp ↦ h.mem.w0 hp (h0 hp), h.mem.cut, h.mem.w32, h.mem.w0⟩
  df := h.df

omit [Kraken.Labels] in
theorem low32_zero (h : w.toNat < 2 ^ 32) (h0 : low .W32 w = 0) : w = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h0
  rw [toNat_low] at this
  have h' : w.toNat % 2 ^ 32 = 0 := this
  rw [Nat.mod_eq_of_lt h] at h'
  exact h'

/-- **An equality's two sides.** -/
theorem split_ok (hK : K.Ok) {E : Env} (hE : E.vars = K.v t w) (hs : Sat K t w s d) (c : SBool) :
    (c.eval E = true → ∃ s' ∈ (split s c).1, ∃ t' w', Sat K t' w' s' d ∧ bud K.T t' s'.ph ≤ bud K.T t s.ph) ∧
      (c.eval E = false → ∃ s' ∈ (split s c).2, ∃ t' w', Sat K t' w' s' d ∧ bud K.T t' s'.ph ≤ bud K.T t s.ph) := by
  have h24 : 24 * K.T < 2 ^ 64 := by have := hK.arr; omega
  have hd := decEq_ok (E := E) hK.two h24 (by rw [hE]; rfl) c
  have h4 : E.vars 4 = BitVec.ofNat 64 t := by rw [hE]; rfl
  have h7 : E.vars 7 = w := by rw [hE]; rfl
  have same : ∀ {l : List St}, s ∈ l → ∃ s' ∈ l, ∃ t' w', Sat K t' w' s' d ∧ bud K.T t' s'.ph ≤ bud K.T t s.ph :=
    fun hl ↦ ⟨s, hl, t, w, hs, Nat.le_refl _⟩
  cases hc : decEq c with
  | yes =>
    simp only [hc] at hd
    simp only [split, hc]
    exact ⟨fun _ ↦ same (List.mem_singleton_self _), fun h ↦ by rw [hd] at h; cases h⟩
  | no =>
    simp only [hc] at hd
    simp only [split, hc]
    exact ⟨fun h ↦ (by rw [hd] at h; cases h), fun _ ↦ same (List.mem_singleton_self _)⟩
  | last =>
    simp only [hc] at hd
    by_cases hp : s.ph = .loop
    · have ht := hs.mem.cut (.inl hp)
      have hl := hd t ht h4
      simp only [split, hc, hp, ite_true]
      refine ⟨fun h ↦ ⟨_, List.mem_singleton_self _, t, w, hs.post (hl.1 h), Nat.zero_le _⟩, fun h ↦ ?_⟩
      have hne : t + 2 ≠ K.T := fun h' ↦ by rw [hl.2 h'] at h; cases h
      refine ⟨_, List.mem_singleton_self _, t + 1, 1#64, hs.next (by omega), ?_⟩
      show K.T - (t + 1) + 1 ≤ K.T - t
      omega
    · simp only [split, hc, hp, ite_false]
      exact ⟨fun _ ↦ same (List.mem_singleton_self _), fun _ ↦ same (List.mem_singleton_self _)⟩
  | once0 =>
    simp only [hc] at hd
    simp only [split, hc]
    refine ⟨fun h ↦ ⟨_, List.mem_singleton_self _, t, w, hs.start fun _ ↦ ?_, Nat.le_refl _⟩, fun _ ↦ same (List.mem_singleton_self _)⟩
    have := hd h
    rw [h7] at this
    exact low32_zero hs.mem.w32 this
  | any =>
    simp only [split, hc]
    exact ⟨fun _ ↦ same (List.mem_singleton_self _), fun _ ↦ same (List.mem_singleton_self _)⟩

theorem branch_ok (hK : K.Ok) {E : Env} (hE : E.vars = K.v t w) (hs : Sat K t w s d) (c : SBool) :
    (c.eval E = true → ∃ s' ∈ (branch s c).1, ∃ t' w', Sat K t' w' s' d ∧ bud K.T t' s'.ph ≤ bud K.T t s.ph) ∧
      (c.eval E = false → ∃ s' ∈ (branch s c).2, ∃ t' w', Sat K t' w' s' d ∧ bud K.T t' s'.ph ≤ bud K.T t s.ph) := by
  cases c with
  | not c =>
    obtain ⟨h1, h2⟩ := split_ok hK hE hs c
    simp only [SBool.eval, Bool.not_eq_true', Bool.not_eq_false']
    exact ⟨h2, h1⟩
  | _ => exact split_ok hK hE hs _

end

section
variable [Host] {K : Ctx} {f : List Directive} {k t i : Nat} {w : BitVec 64} {s : St} {d : MachineData}

theorem at_ok (hf : Frag f k) {C : Cert} {l : Label} {j : Nat} (h : C.at f l = some j) : Kraken.Labels.label! l = Host.addrOf (k + j) := by
  unfold Cert.at at h
  split at h
  · split at h
    · rename_i l' hl
      split at h
      · rename_i he
        cases h
        subst he
        exact hf.label _ _ hl
      · cases h
    · cases h
  · cases h

/-- **Where an instruction that is no call goes on.** -/
theorem exits_ok (hf : Frag f k) (hK : K.Ok) {x : Exit} {outs : List (Nat × St)} (h : exits K.C f i s x = .next outs) {E : Env} (hE : E.vars = K.v t w)
    {st : MachineState} (hs : Sat K t w s st.data) (hp : PcOk E x (Host.addrOf (k + i + 1)) st) : Next K k outs (bud K.T t s.ph) st := by
  cases x with
  | fall =>
    cases h
    exact ⟨_, List.mem_singleton_self _, t, w, hp, hs, Nat.le_refl _⟩
  | jump l =>
    simp only [exits] at h
    split at h
    · rename_i j hj
      cases h
      exact ⟨_, List.mem_singleton_self _, t, w, Eq.trans hp (at_ok hf hj), hs, Nat.le_refl _⟩
    · cases h
  | cond c l =>
    simp only [exits] at h
    split at h
    · rename_i j hj
      cases h
      have hp : st.pc = if c.eval E = true then Kraken.Labels.label! l else Host.addrOf (k + i + 1) := hp
      obtain ⟨h1, h2⟩ := branch_ok hK hE hs c
      by_cases hc : c.eval E = true
      · obtain ⟨s', hm, t', w', hs', hb⟩ := h1 hc
        refine ⟨(j, s'), List.mem_append_left _ (List.mem_map.2 ⟨s', hm, rfl⟩), t', w', ?_, hs', hb⟩
        rw [hp]
        simp only [hc, ite_true]
        exact at_ok hf hj
      · obtain ⟨s', hm, t', w', hs', hb⟩ := h2 (Bool.eq_false_iff.mpr hc)
        refine ⟨(i + 1, s'), List.mem_append_right _ (List.mem_map.2 ⟨s', hm, rfl⟩), t', w', ?_, hs', hb⟩
        rw [hp]
        simp only [hc]
        rfl
    · cases h
  | call l => cases h
  | ret a => cases h

omit [Host] in
theorem exits_call [Kraken.Labels] {C : Cert} {x : Exit} {outs : List (Nat × St)} (h : exits C f i s x = .next outs) (l : Label) : x ≠ .call l := by
  rintro rfl
  cases h

/-! ## The plain instructions -/

omit [Host] in
theorem size_le (x : Word) : x.size ≤ 8 := by
  cases x <;> first | decide | exact Nat.le_refl 8

omit [Host] in
theorem atomOp_ok [Kraken.Labels] {ins : Instr} {e : AddrExpr} {n : Nat} (h : atomOp ins = some (e, n)) :
    memOp ins = some e ∧ ∀ (regs : Reg64s) (p : Std.Rco Int64), AtomicForm ins regs p (operandAddr .W64 e regs p) n := by
  unfold atomOp at h
  split at h
  · cases h; exact ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · cases h; exact ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · cases h

omit [Host] in
theorem MemS.upd [Kraken.Labels] {d : DataMem} (h : MemS K t w s d) (S : SState) : MemS K t w (s.upd S) d :=
  ⟨h.slots, h.gen, h.mem, h.started, h.cut, h.w32, h.w0⟩

/-- An instruction with no memory operand. -/
theorem none_ok (hf : Frag f k) (hK : K.Ok) {ins : Instr} {outs : List (Nat × St)} (h : body K.C f i s ins none = .next outs) (hs : Sat K t w s d) :
    (run ins d (k + i)).AllAcc (fun _ ↦ False) (fun _ ↦ False) (Next K k outs (bud K.T t s.ph)) := by
  simp only [body] at h
  split at h
  · rename_i S x hst
    have hm : Match (K.env t w d [] [] 0#64) (mk s [] [] [] [] []) d := match_mk hs.regs trivial trivial trivial nofun
    refine ((instr_ok ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ (wf_nil d [] 0#64) hm hst (exits_call h)).mono (fun q hq ↦ ?_) (fun q hq ↦ ?_)) |>
      allAcc_imp fun st hst' ↦ ?_
    rotate_left
    · obtain ⟨r, b, n, hr, -⟩ := hq
      simp [Ctx.env, Env.ofMachine] at hr
    · obtain ⟨r, b, n, hr, -⟩ := hq
      simp [Ctx.env, Env.ofMachine] at hr
    · have hsame : ∀ q, st.data.dmem.get? q = d.dmem.get? q := fun q ↦ hst'.1.outside q fun r b n hr ↦ by simp [Ctx.env, Env.ofMachine] at hr
      exact exits_ok (s := s.upd S) hf hK h (E := K.env t w d [] [] 0#64) rfl
        ⟨upd_ok rfl hst'.1, (hs.mem.frame hK (fun q hq ↦ by rw [hsame]; exact hq) fun _ q _ _ _ ↦ hsame q).upd S, Eq.trans hst'.1.df hs.df⟩ hst'.2
  · cases h

/-- An instruction whose memory operand is the word `x`. -/
theorem word_step (hf : Frag f k) (hK : K.Ok) {ins : Instr} {x : Word} {a : Sym} {outs : List (Nat × St)} (h : body K.C f i s ins (some (x, a)) = .next outs)
    (hs : Sat K t w s d) (hw : word K.C a = some x) (h7 : x = .once → Bytes d.dmem (K.adr t .once) 4 w) :
    useOk s ins x = true ∧ (run ins d (k + i)).AllAcc (InRange (K.adr t x) x.size) (fun q ↦ x.rw K.C = true ∧ InRange (K.adr t x) x.size q)
      (Next K k outs (bud K.T t s.ph)) := by
  simp only [body] at h
  split at h
  · rename_i hu
    refine ⟨hu, ?_⟩
    have hh : x.here s = true := (Bool.and_eq_true_iff.mp hu).1
    have ho : ∀ o, x = .slot o → o ∈ K.C.own := fun o e ↦ word_own (e ▸ hw)
    obtain ⟨hn, hz⟩ := word_ok hK hs.mem hh ho
    split at h
    · rename_i S e hst
      split at h
      · rename_i s' hwr
        have hbase : ∀ ro, (K.env t w d [(K.adr t x, x.size)] ro 0#64).base 0 = K.adr t x := fun _ ↦ rfl
        have hm : Match (K.env t w d [(K.adr t x, x.size)] (if x.rw K.C then [] else [0]) 0#64) (atWord K.C s x a) d := by
          refine match_mk hs.regs ⟨rfl, trivial⟩ ?_ ⟨?_, trivial⟩ ?_
          · by_cases hg : x = .got
            · have e : (if x = Word.got then [(gotLabel "syscall", 0)] else ([] : List (Label × Nat))) = [(gotLabel "syscall", 0)] := ite_eq_left hg
              rw [e]
              subst hg
              exact ⟨rfl, trivial⟩
            · have e : (if x = Word.got then [(gotLabel "syscall", 0)] else ([] : List (Label × Nat))) = [] := ite_eq_right hg
              rw [e]
              trivial
          · show a.eval _ = K.adr t x + BitVec.ofInt 64 0
            rw [word_adr (E := K.env t w d _ _ 0#64) rfl hw, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          · intro y hy j hj
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hy)
            obtain ⟨p1, p2⟩ := word_val hs.mem hh hv h7
            show d.dmem.get? (K.adr t x + BitVec.ofNat 64 (0 + j)) = _
            rw [Nat.zero_add, eval_env (E := K.env t w d _ _ 0#64) rfl p1]
            exact p2 j hj
        have hwf := wf_one (K := K) (t := t) (w := w) (d := d) hn (fun j hj ↦ hs.mem.mem.map _ _ (hz j hj)) (if x.rw K.C then [] else [0]) 0#64
        have hsz := size_le x
        refine ((instr_ok ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm hst (exits_call h)).mono (fun q hq ↦ ?_) (fun q hq ↦ ?_)) |>
          allAcc_imp fun st hst' ↦ ?_
        rotate_left
        · obtain ⟨r, b, n, hr, j, hj, rfl⟩ := hq
          obtain ⟨-, rfl, rfl⟩ := one_region hr
          exact inRange_at hj (by omega)
        · obtain ⟨r, b, n, hr, hro, j, hj, rfl⟩ := hq
          obtain ⟨rfl, rfl, rfl⟩ := one_region hr
          refine ⟨?_, inRange_at hj (by omega)⟩
          cases hrw : x.rw K.C with
          | true => rfl
          | false =>
            refine absurd ?_ hro
            show 0 ∈ (if x.rw K.C = true then ([] : List Nat) else [0])
            rw [hrw]
            exact List.mem_singleton_self _
        · obtain ⟨m1, m2, m3, m4⟩ := wrote_ok (s1 := s.upd S) hK hs.mem hh ho hst'.1 ⟨rfl, rfl, rfl, rfl⟩ hwr
          have hr := upd_ok (s := s) (K := K) (t := t) (w := w) (E := K.env t w d _ _ 0#64) rfl hst'.1
          rw [← m4]
          exact exits_ok hf hK h (E := K.env t w d _ _ 0#64) rfl
            ⟨⟨by rw [m2]; exact hr.regs, by rw [m3]; exact hr.zf⟩, m1, Eq.trans hst'.1.df hs.df⟩ hst'.2
      · cases h
    · cases h
  · cases h

/-- **An instruction that is no call**: it uses no memory, or the one word `x`, which it may use here; the generation and a parker word by an atomic access. -/
theorem plain_ok (hf : Frag f k) (hK : K.Ok) {ins : Instr} {outs : List (Nat × St)} (h : plain K.C f i s ins = .next outs) (hs : Sat K t w s d) :
    (run ins d (k + i)).AllAcc (fun _ ↦ False) (fun _ ↦ False) (Next K k outs (bud K.T t s.ph)) ∨
      ∃ x : Word, x.here s = true ∧ (∀ o, x = .slot o → o ∈ K.C.own) ∧
        (run ins d (k + i)).AllAcc (InRange (K.adr t x) x.size) (fun q ↦ x.rw K.C = true ∧ InRange (K.adr t x) x.size q) (Next K k outs (bud K.T t s.ph)) ∧
        (x = .gen ∨ x = .park → AtomicForm ins d.regs ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ (K.adr t x) x.size) := by
  unfold plain at h
  split at h
  · cases h
  · exact .inl (none_ok hf hK h hs)
  · rename_i x a ha
    refine .inr ⟨x, ?_⟩
    -- The operand and its word.
    unfold access at ha
    split at ha
    · cases ha
    rename_i e he
    split at ha
    rotate_left
    · cases ha
    rename_i a' hadr
    obtain ⟨x', hw, hx⟩ := Option.map_eq_some_iff.1 ha
    cases hx
    have hm0 : Match (K.env t w d [] [] 0#64) (mk s [] [] [] [] []) d := match_mk hs.regs trivial trivial trivial nofun
    have haddr : operandAddr .W64 e d.regs ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ = K.adr t x :=
      Eq.trans (hm0.addr hadr _) (word_adr (E := K.env t w d [] [] 0#64) rfl hw)
    have hown : ∀ o, x = .slot o → o ∈ K.C.own := fun o e ↦ word_own (e ▸ hw)
    -- The word in place of the last `Once` word.
    have main : ∀ {s1 : St} {w1 : BitVec 64}, body K.C f i s1 ins (some (x, a)) = .next outs → Sat K t w1 s1 d →
        (x = .once → Bytes d.dmem (K.adr t .once) 4 w1) → s1.ph = s.ph → s1.started = s.started →
        x.here s = true ∧ (∀ o, x = .slot o → o ∈ K.C.own) ∧
          (run ins d (k + i)).AllAcc (InRange (K.adr t x) x.size) (fun q ↦ x.rw K.C = true ∧ InRange (K.adr t x) x.size q) (Next K k outs (bud K.T t s.ph)) ∧
          (x = .gen ∨ x = .park → AtomicForm ins d.regs ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ (K.adr t x) x.size) := by
      intro s1 w1 h1 hs1 h7 e1 e2
      obtain ⟨hu, hr⟩ := word_step hf hK h1 hs1 hw h7
      rw [e1] at hr
      obtain ⟨hh, hat⟩ := Bool.and_eq_true_iff.mp hu
      refine ⟨?_, hown, hr, fun hx ↦ ?_⟩
      · have e : x.here s1 = x.here s := by cases x <;> simp only [Word.here, e1, e2]
        rw [← e]
        exact hh
      · have hat : (atomOp ins).any (fun y ↦ decide (y.2 = x.size)) = true := by
          rcases hx with rfl | rfl <;> simpa using hat
        cases hao : atomOp ins with
        | none => rw [hao] at hat; cases hat
        | some y =>
          obtain ⟨e', n⟩ := y
          rw [hao] at hat
          have hn : n = x.size := by simpa using hat
          obtain ⟨he', hform⟩ := atomOp_ok hao
          rw [he] at he'
          cases he'
          have := hform d.regs ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩
          rw [haddr, hn] at this
          exact this
    by_cases hx : x = .once
    · subst hx
      simp only [ite_true] at h
      have hh : Word.here s .once = true := by
        simp only [body] at h
        split at h
        · rename_i hu
          exact (Bool.and_eq_true_iff.mp hu).1
        · cases h
      obtain ⟨-, hz⟩ := word_ok hK hs.mem hh hown
      have hat : WordAt d.dmem (K.adr t .once) 4 (wordOf d.dmem (K.adr t .once) 4) := ⟨fun j hj ↦ hs.mem.mem.map _ _ (hz j hj), rfl⟩
      have hlt : wordOf d.dmem (K.adr t .once) 4 < 2 ^ 32 := wordOf_lt_pow d.dmem (K.adr t .once) 4
      have hto : (BitVec.ofNat 64 (wordOf d.dmem (K.adr t .once) 4)).toNat = wordOf d.dmem (K.adr t .once) 4 := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine main h (hs.drop7 (w' := BitVec.ofNat 64 (wordOf d.dmem (K.adr t .once) 4)) (by rw [hto]; exact hlt) fun _ h0 ↦ ?_)
        (fun _ ↦ .of_wordAt hat (by omega)) rfl rfl
      have h0 := congrArg BitVec.toNat h0
      rw [hto] at h0
      have h0 : wordOf d.dmem (K.adr t .once) 4 = 0 := h0
      rw [h0] at hat
      exact hat
    · simp only [hx, ite_false] at h
      exact main h hs (fun e ↦ absurd e hx) rfl rfl

end

end

end ProverAsm.Runtime.Open
