module

public import Elf.X64.Sym.Cfg.Frame
public import ProverAsm.Runtime.OpenKit
public import ProverAsm.Runtime.Word

/-!
# A dispatch site's window: calls, the other threads, and `QuietOpen`

`drain_ok` and `sys_ok` are the window's two kinds of calls; a call reads no word but `syscall`'s GOT slot and writes its return address. `Pos.others`: what the other threads do keeps
a state of the window. `quietOpen_of` puts them together.
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Quiet (Frag allAcc_imp instr_ok run1)

public section

/-! ## A call's accesses -/

theorem req_ok {R W : BitVec 64 → Prop} {P : MachineState → Prop} {A : BitVec 64} {n : UInt64} {ok : Unit → Effects}
    (h : (Kraken.require_access .require_read_access A n ok).AllAcc R W P) : (ok ()).AllAcc R W P := by
  unfold Kraken.require_access at h
  dsimp only at h
  split at h
  · exact h.2
  · exact h.2.2

theorem req_okw {R W : BitVec 64 → Prop} {P : MachineState → Prop} {A : BitVec 64} {n : UInt64} {ok : Unit → Effects}
    (h : (Kraken.require_access .require_write_access A n ok).AllAcc R W P) : (ok ()).AllAcc R W P := by
  unfold Kraken.require_access at h
  dsimp only at h
  split at h
  · exact h.2
  · exact h.2.2

/-- **A call reads its target's word only**, and writes the word below RSP. -/
theorem call_acc [Kraken.Labels] {t : RelRegOrMem} {d : MachineData} {p : Std.Rco Int64} {R R' W : BitVec 64 → Prop} {P : MachineState → Prop}
    (h : (Directive.interp (.instr (.regular .W64 .W64 (.call t))) d p (fun s' ↦ .done ⟨s', p.upper⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R W P)
    (hw : ∀ j < 8, W (d.regs.get64 .rsp - 8#64 + BitVec.ofNat 64 j))
    (hr : ∀ a, t = .mem a → ∀ j < 8, R' (operandAddr .W64 a d.regs p + BitVec.ofNat 64 j)) :
    (Directive.interp (.instr (.regular .W64 .W64 (.call t))) d p (fun s' ↦ .done ⟨s', p.upper⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R' W P := by
  have st : ∀ (a : BitVec 64) (d1 : MachineData) (A : BitVec 64), A = d.regs.get64 .rsp - 8#64 →
      (d1.store A (w := .W64) p.upper.toBitVec (fun s' ↦ .done ⟨s', .ofBitVec a⟩)).AllAcc R W P →
      (d1.store A (w := .W64) p.upper.toBitVec (fun s' ↦ .done ⟨s', .ofBitVec a⟩)).AllAcc R' W P := by
    intro a d1 A hA h
    unfold MachineData.store at h ⊢
    refine Kraken.Effects.AllAcc.write (n := 8) (by rw [hA]; exact hw) ?_
    have h := req_okw h
    revert h
    split <;> exact id
  cases t with
  | rel c => exact st _ _ _ rfl h
  | reg r => exact st _ _ _ rfl h
  | mem a =>
    refine Kraken.Effects.AllAcc.read (n := 8) (hr a rfl) ?_
    have h := req_ok h
    revert h
    split
    · exact st _ _ _ rfl
    · exact id

section
variable [Kraken.Labels] {K : Ctx} {t : Nat} {w : BitVec 64} {s : St}

theorem form_reg {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {r : Reg64} {v : Sym} (h : (S.reg r).map form = some (form v)) :
    d.regs.get64 r = v.eval E := by
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.1 h
  exact (hm.regs r u hu).trans (eval_of_form he)

theorem sp8_eval {E : Env} (hE : E.vars = K.v t w) : sp8.eval E = K.F - 8#64 := by
  unfold sp8
  rw [eval_mkSub64]
  simp only [Sym.eval]
  rw [hE]
  rfl

omit [Kraken.Labels] in
/-- Two values of the same bytes. -/
theorem Bytes.same {d d' : DataMem} {a : BitVec 64} {n : Nat} {v : BitVec 64} (h : Bytes d a n v) (h' : Bytes d' a n v) {q : BitVec 64} (hq : InRange a n q) :
    d.get? q = d'.get? q := by
  have h1 := h _ hq
  have h2 := h' _ hq
  rw [at_off] at h1 h2
  rw [h1, h2]

theorem written {E : Env} {a : BitVec 64} {i : Nat} (hi : i < 8) : memByte E [⟨0, 0, 8, .retAddr⟩] 0 a i = some (byteOf E.ret i) := by
  have hf : findWrite 0 i [⟨0, 0, 8, Sym.retAddr⟩] = some (Sym.retAddr, i) := by simp [findWrite, hi]
  unfold memByte
  rw [hf]
  simp only [Sym.eval]

omit [Kraken.Labels] in
/-- Two pieces of memory with no common byte are apart. -/
theorem apart_of {a b : BitVec 64} {n m : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + m ≤ 2 ^ 64) (hn : 0 < n) (hm : 0 < m)
    (h : ∀ q, InRange a n q → ¬ InRange b m q) : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat := by
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.le_total a.toNat b.toNat with h' | h'
  · exact h b ((inRange_iff ha).2 (by omega)) ((inRange_iff hb).2 (by omega))
  · exact h a ((inRange_iff ha).2 (by omega)) ((inRange_iff hb).2 (by omega))

theorem slot_stk (hK : K.Ok) {q : BitVec 64} (hq : InRange (K.F - 8#64) 8 q) : K.In .stk q := by
  have := hK.stk
  have := K.F.isLt
  show InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q
  unfold InRange at *
  bv_omega

theorem slot_nw (hK : K.Ok) : (K.F - 8#64).toNat + 8 ≤ 2 ^ 64 := by
  have := hK.stk
  have := K.F.isLt
  bv_omega

/-- The return address's place. -/
theorem slot_map (hK : K.Ok) {d : DataMem} (h : Mem K d) : ∀ j < 8, (d.get? (K.F - 8#64 + BitVec.ofNat 64 j)).isSome := fun j hj ↦
  h.map .stk _ (slot_stk hK (inRange_at hj (by decide)))

end

section
variable [Host] {K : Ctx} {f : List Directive} {k t i : Nat} {w : BitVec 64} {s : St} {d : MachineData}

/-- **`drain`'s call.** -/
theorem drain_ok (hK : K.Ok) {fin : Vals} {c : RelRegOrMem} (h : callDrain K.C fin s c = .done) (hs : Sat K t w s d) (hV : View K fin (Host.addrOf (k + i + 1))) :
    (run (.regular .W64 .W64 (.call c)) d (k + i)).AllAcc (fun _ ↦ False) (InRange (K.F - 8#64) 8) (AtDrain K) := by
  unfold callDrain at h
  split at h
  rotate_left
  · cases h
  rename_i _ c' S l hst
  split at h
  rotate_left
  · cases h
  rename_i hc
  obtain ⟨rfl, h1, h2, h3, h4, h5, h6⟩ := hc
  have hE : (K.env t w d [(K.F - 8#64, 8)] [] (Host.addrOf (k + i + 1)).toBitVec).vars = K.v t w := rfl
  have hm : Match (K.env t w d [(K.F - 8#64, 8)] [] (Host.addrOf (k + i + 1)).toBitVec) (atCall s) d := by
    refine match_mk hs.regs ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩ nofun
    show sp8.eval _ = K.F - 8#64 + BitVec.ofInt 64 0
    rw [sp8_eval hE, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hwf := wf_one (K := K) (t := t) (w := w) (d := d) (slot_nw hK) (slot_map hK hs.mem.mem) [] (Host.addrOf (k + i + 1)).toBitVec
  have hr := stepOp_ok (w := .W64) (.call (.rel c')) _ S _ d ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm hst fun _ _ ↦ rfl
  have hr' := (hr.mono (Wr' := InRange (K.F - 8#64) 8) (fun _ h ↦ h) fun q hq ↦ by
    obtain ⟨r, b, n, hr, -, j, hj, rfl⟩ := hq
    obtain ⟨-, rfl, rfl⟩ := one_region hr
    exact inRange_at hj (by decide)) |> allAcc_imp (Q := AtDrain K) fun st hst' ↦ ?post
  case post =>
    obtain ⟨hm', hpc, -⟩ := hst'
    refine ⟨hpc, (form_reg hm' h2).trans (sp8_eval hE), (form_reg hm' h1).trans (by simp only [Sym.eval]; rfl), hm'.df.trans hs.df, fun r hr ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨h6a, h6b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h6 r hr)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h6a
      have h6 := of_decide_eq_true h6b
      rw [hu] at h6
      obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.1 h6.symm
      obtain ⟨p1, p2⟩ := hV.regs r hr v' hv'
      have hvr := hm'.regs r u hu
      rw [← eval_of_form he, eval_env hE (pureS_nil p1), eval_fix (t' := 0) (w' := 1#64) p1] at hvr
      exact hvr.trans p2.symm
    have hoff : ∀ q, ¬ InRange (K.F - 8#64) 8 q → st.data.dmem.get? q = d.dmem.get? q := fun q hq ↦ off_one (slot_nw hK) hm' hq
    have hz : ∀ z q, z ≠ .stk → K.In z q → st.data.dmem.get? q = d.dmem.get? q := fun z q hz hq ↦ hoff q fun hq' ↦ hz (hK.excl _ _ q hq (slot_stk hK hq'))
    rcases hq with ⟨o, ho, hq⟩ | hq | hq
    · obtain ⟨h5a, h5b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h5 o ho)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h5a
      have h5b := of_decide_eq_true h5b
      rw [hv] at h5b
      obtain ⟨v', hv', he⟩ := Option.map_eq_some_iff.1 h5b.symm
      obtain ⟨p1, p2⟩ := hV.wr o ho v' hv'
      have hown : o ∈ K.C.own := List.mem_append_right _ ho
      have hin : K.In .own q := ⟨o, hown, hq⟩
      rw [hz .own q nofun hin]
      have hb : Bytes d.dmem (K.F + BitVec.ofNat 64 o) 8 (v.eval (K.E t w)) :=
        (lookup_of_allOf (P := fun o v ↦ Bytes d.dmem (K.F + BitVec.ofNat 64 o) 8 (v.eval (K.E t w))) (fun a b h ↦ by simpa using h)
          (Cfg.allOf_of_forall fun x hx ↦ (hs.mem.slots x hx).2.2) hv)
      rw [← eval_of_form (E := K.E t w) he, eval_fix (t' := 0) (w' := 1#64) p1] at hb
      exact hb.same p2 hq
    · have hb : Bytes st.data.dmem (K.F - 8#64) 8 (Host.addrOf (k + i + 1)).toBitVec := fun j hj ↦ by
        have := at_one hm' hj
        rw [h3, written hj] at this
        exact this
      exact hb.same hV.ret hq
    · have hin : K.In .pool q := by
        have := hK.pool
        show InRange K.p poolBytes q
        unfold InRange poolBytes at *
        omega
      rw [hz .pool q nofun hin]
      have hb := hs.mem.gen.2
      rw [eval_of_form (E := K.E t w) h4] at hb
      simp only [Sym.eval, add_apply] at hb
      exact hb.same hV.gen hq
  · -- RSP before the call is the frame's.
    have hsp : d.regs.get64 .rsp - 8#64 = K.F - 8#64 := by
      obtain ⟨l, -, sp, hsp, S₁, hS, hS', -⟩ : ∃ l, (atCall s).target (.rel c') = some l ∧ ∃ sp, (atCall s).reg .rsp = some sp ∧
          ∃ S₁, ((atCall s).setReg .rsp (some (mkSub64 sp (.lit 8)))).storeAt (mkSub64 sp (.lit 8)) 8 .retAddr = some S₁ ∧ S₁ = S ∧ True := by
        have hst : Step.call (.rel c') (atCall s) = some (S, .call drainLabel) := hst
        simp only [Step.call, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨l, hl, sp, hsp, S₁, hS, e, -⟩ := hst
        exact ⟨l, hl, sp, hsp, S₁, hS, e, trivial⟩
      subst hS'
      have hreg : S₁.reg .rsp = some (mkSub64 sp (.lit 8)) := by
        rw [SState.storeAt_reg hS, SState.reg_setReg_of hsp]
      rw [hreg] at h2
      have := eval_of_form (E := K.env t w d [(K.F - 8#64, 8)] [] (Host.addrOf (k + i + 1)).toBitVec) (Option.some.inj h2)
      rw [sp8_eval hE, eval_mkSub64] at this
      rw [hm.regs .rsp sp hsp]
      exact this
    refine call_acc hr' (fun j hj ↦ ?_) nofun
    rw [hsp]
    exact inRange_at hj (by decide)

omit [Host] in
theorem two_regions [Kraken.Labels] {a b c : BitVec 64} {r n : Nat} {ret : BitVec 64} (h : (K.env t w d [(a, 8), (b, 8)] [1] ret).regions[r]? = some (c, n)) :
    n = 8 ∧ (r = 0 ∧ c = a ∨ r = 1 ∧ c = b) := by
  have h : [(a, 8), (b, 8)][r]? = some (c, n) := h
  match r, h with
  | 0, h => cases h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | 1, h => cases h; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | r + 2, h => simp at h

/-- **The futex wake's call.** -/
theorem sys_ok (hK : K.Ok) {c : RelRegOrMem} {outs : List (Nat × St)} (h : callSys i s c = .next outs) (hs : Sat K t w s d) :
    outs = [(i + 1, s.woke)] ∧ (run (.regular .W64 .W64 (.call c)) d (k + i)).AllAcc (InRange (gotAddr "syscall") 8) (InRange (K.F - 8#64) 8)
      (AtSys K t w s (Host.addrOf (k + i + 1))) := by
  unfold callSys at h
  split at h
  rotate_left
  · cases h
  rename_i S l hst
  split at h
  rotate_left
  · cases h
  rename_i hc
  cases h
  refine ⟨rfl, ?_⟩
  obtain ⟨rfl, h0, h1, h1', h2, h3, h4⟩ := hc
  have hE : (K.env t w d [(K.F - 8#64, 8), (gotAddr "syscall", 8)] [1] (Host.addrOf (k + i + 1)).toBitVec).vars = K.v t w := rfl
  have hm : Match (K.env t w d [(K.F - 8#64, 8), (gotAddr "syscall", 8)] [1] (Host.addrOf (k + i + 1)).toBitVec) (atSys s) d := by
    refine match_mk hs.regs ⟨rfl, rfl, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ fun x hx j hj ↦ ?_
    · show sp8.eval _ = K.F - 8#64 + BitVec.ofInt 64 0
      rw [sp8_eval hE, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [List.mem_singleton] at hx
      subst hx
      show d.dmem.get? (gotAddr "syscall" + BitVec.ofNat 64 (0 + j)) = _
      rw [Nat.zero_add]
      simp only [Sym.eval]
      exact hs.mem.mem.got j hj
  have hap := apart_of (slot_nw hK) hK.got (by decide) (by decide) fun q hq hq' ↦ nomatch hK.excl .stk .got q (slot_stk hK hq) hq'
  have hwf : (K.env t w d [(K.F - 8#64, 8), (gotAddr "syscall", 8)] [1] (Host.addrOf (k + i + 1)).toBitVec).WFRo := {
    noWrap := fun r b n hr ↦ by
      obtain ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := two_regions hr
      · exact slot_nw hK
      · exact hK.got
    mapped := fun r b n hr j hj ↦ by
      obtain ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := two_regions hr
      · exact slot_map hK hs.mem.mem j hj
      · exact hs.mem.mem.map .got _ (inRange_at hj (by decide))
    disjointOf := fun r r' b b' n n' hro hne hr hr' ↦ by
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := two_regions hr
      · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := two_regions hr'
        · exact absurd rfl hne
        · exact hap
      · exact absurd (List.mem_singleton_self 1) hro }
  have hr := stepOp_ok (w := .W64) (.call c) _ S _ d ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm hst fun _ _ ↦ rfl
  have hr' := (hr.mono (Wr' := InRange (K.F - 8#64) 8) (fun _ h ↦ h) fun q hq ↦ by
    obtain ⟨r, b, n, hr, hro, j, hj, rfl⟩ := hq
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := two_regions hr
    · exact inRange_at hj (by decide)
    · exact absurd (List.mem_singleton_self 1) hro) |> allAcc_imp (Q := AtSys K t w s (Host.addrOf (k + i + 1))) fun st hst' ↦ ?post
  case post =>
    obtain ⟨hm', hpc, -⟩ := hst'
    have hoff : ∀ q, ¬ InRange (K.F - 8#64) 8 q → st.data.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
      by_cases hg : InRange (gotAddr "syscall") 8 q
      · have := hm'.mem 1 (gotAddr "syscall") 8 rfl _ hg
        rw [at_off, h3] at this
        rw [this]
        show d.dmem.get? (gotAddr "syscall" + BitVec.ofNat 64 _) = _
        rw [at_off]
      · refine hm'.outside q fun r b n hr ↦ ?_
        obtain ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := two_regions hr
        · rwa [← inRange_iff (slot_nw hK)]
        · rwa [← inRange_iff hK.got]
    have hret : Bytes st.data.dmem (K.F - 8#64) 8 (Host.addrOf (k + i + 1)).toBitVec := fun j hj ↦ by
      have := hm'.mem 0 (K.F - 8#64) 8 rfl j hj
      rw [h3, written hj] at this
      exact this
    refine ⟨hpc, (form_reg hm' h2).trans (sp8_eval hE), (form_reg hm' h1).trans (by simp only [Sym.eval]), (form_reg hm' h1').trans (by simp only [Sym.eval]),
      hm'.df.trans hs.df, hret, fun x hx hsv hne ↦ ?_, hs.mem.frame hK (fun q hq ↦ ?_) fun z q _ hz hq ↦ hoff q fun hq' ↦ hz (hK.excl _ _ q hq (slot_stk hK hq'))⟩
    · have hp := (hs.regs.regs x hx).1
      have hmem : x ∈ s.woke.regs.drop 1 := List.mem_filter.2 ⟨hx, by rw [hsv]; simpa using hne⟩
      exact ⟨hp, (form_reg hm' (of_decide_eq_true (List.all_eq_true.mp h4 x hmem))).trans (eval_env hE hp)⟩
    · by_cases hq' : InRange (K.F - 8#64) 8 q
      · have := hret _ hq'
        rw [at_off] at this
        rw [this]
        rfl
      · rw [hoff q hq']
        exact hq
  · have hsp : d.regs.get64 .rsp - 8#64 = K.F - 8#64 := by
      have hst : Step.call c (atSys s) = some (S, .call "syscall") := hst
      simp only [Step.call, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨l, hl, sp, hsp, S₁, hS, rfl, -⟩ := hst
      have hreg : S₁.reg .rsp = some (mkSub64 sp (.lit 8)) := by
        rw [SState.storeAt_reg hS, SState.reg_setReg_of hsp]
      rw [hreg] at h2
      have := eval_of_form (E := K.env t w d [(K.F - 8#64, 8), (gotAddr "syscall", 8)] [1] (Host.addrOf (k + i + 1)).toBitVec) (Option.some.inj h2)
      rw [sp8_eval hE, eval_mkSub64] at this
      rw [hm.regs .rsp sp hsp]
      exact this
    refine call_acc hr' (fun j hj ↦ ?_) fun a ha j hj ↦ ?_
    · rw [hsp]
      exact inRange_at hj (by decide)
    · subst ha
      have h0 := of_decide_eq_true h0
      have : operandAddr .W64 a d.regs ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ = gotAddr "syscall" :=
        Eq.trans (hm.addr h0 _) (by simp only [Sym.eval]; rfl)
      rw [this]
      exact inRange_at hj (by decide)

omit [Host] in
theorem saved_callee {r : Reg64} (h : saved.contains r = true) (hne : r ≠ .rsp) : calleeSaved r = true := by
  cases r <;> first | rfl | exact absurd rfl hne | cases h

omit [Host] in
/-- The return address that the word below the frame holds. -/
theorem ret_eq [Kraken.Labels] {st : MachineState} {ret : Int64} (hsp : rspOf st.data = K.F - 8#64) (h : Bytes st.data.dmem (K.F - 8#64) 8 ret.toBitVec) :
    retOf st.data = ret := by
  have hw := h.wordAt (BitVec.isLt _)
  rw [NativeRustcX64.retOf_eq_word, hsp, word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

/-- **After the futex wake** the site is at the next directive, with its callee-saved registers. -/
theorem AtSys.back (hK : K.Ok) {ret : Int64} {st st' : MachineState} (h : AtSys K t w s ret st) {S' : Nat} (hS : S' ≤ K.N)
    (hr : RetOf (fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) st.data st') : st'.pc = ret ∧ Sat K t w s.woke st'.data := by
  obtain ⟨hpc, hsp, ⟨hso, hsv, hk⟩, hdf⟩ := hr
  refine ⟨hpc.trans (ret_eq h.rsp h.ret), ⟨fun x hx ↦ ?_, nofun⟩, ?_, hdf⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨rfl, ?_⟩
      simp only [Sym.eval]
      show rspOf st'.data = K.F
      rw [hsp, h.rsp, BitVec.sub_add_cancel]
    · obtain ⟨hx, hc⟩ := List.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have h2 := of_decide_eq_true h2
      obtain ⟨p1, p2⟩ := h.regs x hx h1 h2
      exact ⟨p1, (hsv x.1 (saved_callee h1 h2)).trans p2⟩
  · have hm : MemS K t w s st'.data.dmem := h.mem.frame hK hk fun z q _ hz hq ↦ hso q fun hq' ↦ hz (hK.excl _ _ q hq (by
      have := hK.stk
      have := K.F.isLt
      show InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q
      unfold scratch at hq'
      rw [h.rsp] at hq'
      unfold InRange at *
      bv_omega))
    exact ⟨hm.slots, hm.gen, hm.mem, hm.started, hm.cut, hm.w32, hm.w0⟩

/-! ## The other threads -/

/-- What the others keep of the words that the window uses. -/
structure Kept' [Kraken.Labels] (K : Ctx) (keep : BitVec 64 → Prop) : Prop where
  own : ∀ q, K.In .own q → keep q
  stk : ∀ q, K.In .stk q → keep q
  gen : ∀ q, InRange K.p 8 q → keep q
  arr : ∀ q, InRange (K.p + BitVec.ofNat 64 poolWorkers) 16 q → keep q
  got : ∀ q, K.In .got q → keep q

omit [Host] in
theorem thr_bytes [Kraken.Labels] {d : DataMem} {j : Nat} {x : BitVec 64} (hm : ∀ o < 8, (d.get? (K.wp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o)).isSome)
    (h : threadOf d K.wp j = x) : Bytes d (K.wp + BitVec.ofNat 64 (24 * j)) 8 x := by
  have hw : WordAt d (K.wp + BitVec.ofNat 64 (24 * j)) 8 (wordOf d (K.wp + BitVec.ofNat 64 (24 * j)) 8) := ⟨hm, rfl⟩
  have := Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  rw [← h]
  exact this

omit [Host] in
theorem thr_of_bytes [Kraken.Labels] {d : DataMem} {j : Nat} {x : BitVec 64} (h : Bytes d (K.wp + BitVec.ofNat 64 (24 * j)) 8 x) : threadOf d K.wp j = x := by
  have hw := h.wordAt (BitVec.isLt _)
  show BitVec.ofNat 64 (wordOf d (K.wp + BitVec.ofNat 64 (24 * j)) 8) = x
  rw [hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- **What the others do keeps the memory's part.** -/
theorem MemS.others [Kraken.Labels] (hK : K.Ok) {keep : BitVec 64 → Prop} (hk : Kept' K keep) {d d' : DataMem} (h : MemS K t w s d)
    (ho : OthersOpen K.T K.p K.wp K.thr keep d d') : MemS K t w s d' := by
  obtain ⟨h1, h2, h3⟩ := ho
  have harr := hK.arr
  have hmap : ∀ z q, K.In z q → (d'.get? q).isSome := fun z q hq ↦ by
    have hm := h.mem.map z q hq
    cases z with
    | pool => exact h2 q (.inl hq) hm
    | arr => exact h2 q (.inr (.inl hq)) hm
    | recd => exact h2 q (.inr (.inr hq)) hm
    | own => rw [h1 q (hk.own q hq)]; exact hm
    | stk => rw [h1 q (hk.stk q hq)]; exact hm
    | got => rw [h1 q (hk.got q hq)]; exact hm
  have hgen : ∀ {q}, InRange K.p 8 q → d'.get? q = d.get? q := fun hq ↦ h1 _ (hk.gen _ hq)
  have hlen : ∀ {q}, InRange (K.p + BitVec.ofNat 64 576) 16 q → d'.get? q = d.get? q := fun hq ↦ h1 _ (hk.arr _ hq)
  have once : ∀ {j}, 0 < j → j < K.T → WordAt d (onceAddr K.wp j) 4 0 → WordAt d' (onceAddr K.wp j) 4 0 := fun h0 hj hw ↦ ((h3 _ h0 hj).1 hw).1
  refine ⟨fun x hx ↦ ?_, ⟨h.gen.1, h.gen.2.congr fun j hj ↦ hgen (inRange_at hj (by decide))⟩, ⟨h.mem.wp.congr fun j hj ↦ hlen (inRange_at (by omega) (by decide)),
    h.mem.len.congr fun j hj ↦ hlen ?_, h.mem.got.congr fun j hj ↦ h1 _ (hk.got _ (inRange_at hj (by decide))), hmap, fun j h0 hj hw ↦ ?_⟩,
    fun a b ↦ once (Nat.succ_pos _) (h.cut (.inl b)) (h.started a b), h.cut, h.w32, fun a b ↦ once (Nat.succ_pos _) (h.cut (.inl a)) (h.w0 a b)⟩
  · obtain ⟨a, b, c⟩ := h.slots x hx
    exact ⟨a, b, c.congr fun j hj ↦ h1 _ (hk.own _ ⟨x.1, b, inRange_at hj (by decide)⟩)⟩
  · rw [show K.p + BitVec.ofNat 64 584 + BitVec.ofNat 64 j = K.p + BitVec.ofNat 64 576 + BitVec.ofNat 64 (8 + j) by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]]
    exact inRange_at (by omega) (by decide)
  · refine thr_bytes (fun o ho ↦ hmap .arr _ ?_) ?_
    · show InRange K.wp (24 * K.T) _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_at (by omega) harr'
    · by_cases hw0 : WordAt d (onceAddr K.wp j) 4 0
      · rw [((h3 j h0 hj).1 hw0).2]
        exact thr_of_bytes (h.mem.hdl j h0 hj hw0)
      · exact (h3 j h0 hj).2 hw0 hw
where
  harr' : 24 * K.T ≤ 2 ^ 64 := by have := hK.arr; omega

/-- **What the others do keeps a state of the window, with its bound.** -/
theorem Pos.others (hK : K.Ok) {fin : Vals} {hd : St} {M r : Nat} {keep : BitVec 64 → Prop} (hk : Kept' K keep) {st : MachineState} {d' : DataMem}
    (h : Pos K fin f k hd M r st) (ho : OthersOpen K.T K.p K.wp K.thr keep st.data.dmem d') : Pos K fin f k hd M r ⟨{ st.data with dmem := d' }, st.pc⟩ := by
  cases h with
  | drain h =>
    refine .drain ⟨h.pc, h.rsp, h.rdi, h.df, h.saved, fun q hq ↦ (ho.1 q ?_).trans (h.mem q hq)⟩
    rcases hq with ⟨o, h1, h2⟩ | hq | hq
    · exact hk.own q ⟨o, List.mem_append_right _ h1, h2⟩
    · exact hk.stk q (slot_stk hK hq)
    · exact hk.gen q hq
  | «at» h1 h2 h3 h4 => exact .at h1 h2 h3 ⟨⟨h4.regs.regs, h4.regs.zf⟩, h4.mem.others hK hk ho, h4.df⟩
  | sys h1 h2 h3 =>
    exact .sys h1 h2 ⟨h3.pc, h3.rsp, h3.rdi, h3.rdx, h3.df, h3.ret.congr fun j hj ↦ ho.1 _ (hk.stk _ (slot_stk hK (inRange_at hj (by decide)))), h3.regs,
      h3.mem.others hK hk ho⟩

/-! ## The loop's cut -/

omit [Host] in
/-- A state that meets the cut's is one of the cut's, for the index that `e` gives. -/
theorem meets_ok [Kraken.Labels] {e : Sym} {h : St} (hm : meets e s h = true) (hh : h.isHead K.C = true) (hs : Sat K t w s d) {t0 : Nat}
    (he : e.eval (K.E t w) = BitVec.ofNat 64 t0) (ht : t0 + 1 < K.T) : Sat K t0 1#64 h d := by
  unfold meets at hm
  unfold St.isHead at hh
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm hh
  obtain ⟨⟨m1, m2⟩, m3⟩ := hm
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hh
  refine ⟨⟨fun x hx ↦ ⟨pureS_nil (c1 x hx), ?_⟩, fun c hc ↦ (by rw [hc] at c4; cases c4)⟩, ⟨fun x hx ↦ ⟨(c2 x hx).1, List.mem_append.2 (List.mem_append.1 (c2 x hx).2), ?_⟩,
    ⟨c3, ?_⟩, hs.mem.mem, fun h' ↦ (by rw [h'] at c5; cases c5), fun _ ↦ ht, by decide, fun _ h ↦ absurd h (by decide)⟩, hs.df⟩
  · obtain ⟨v, hv, hf⟩ := Option.map_eq_some_iff.1 (m1 x hx)
    have hr := lookup_of_allOf (P := fun r v ↦ d.regs.get64 r = v.eval (K.E t w)) (fun _ _ ↦ Reg64.eq_of_beq) (Cfg.allOf_of_forall fun y hy ↦ (hs.regs.regs y hy).2) hv
    refine hr.trans ((eval_of_form hf).trans (sub4_eval (vs := [5, 7]) (fun _ ↦ he) (fun j hj h4 ↦ ?_) x.2 (c1 x hx)))
    refine K.v_eq (fun h' ↦ ?_) fun h' ↦ ?_
    · rcases h' with rfl | rfl
      · exact absurd rfl h4
      · cases hj
    · subst h'; cases hj
  · obtain ⟨v, hv, hf⟩ := Option.map_eq_some_iff.1 (m2 x hx)
    have hb := lookup_of_allOf (P := fun o v ↦ Bytes d.dmem (K.F + BitVec.ofNat 64 o) 8 (v.eval (K.E t w))) (fun a b h ↦ by simpa using h)
      (Cfg.allOf_of_forall fun y hy ↦ (hs.mem.slots y hy).2.2) hv
    rw [eval_of_form hf, eval_fix (t' := t0) (w' := 1#64) (c2 x hx).1] at hb
    exact hb
  · have hb := hs.mem.gen.2
    rw [eval_of_form m3, eval_fix (t' := t0) (w' := 1#64) c3] at hb
    exact hb


/-! ## Each state's next instruction -/

/-- A directive's effects are one step, or the directive is empty and the machine is at the next one. -/
theorem go {dir : Directive} (hf : Frag f k) (hd : f[i]? = some dir) {R W : BitVec 64 → Prop} {P : MachineState → Prop}
    (h : (dir.interp d ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (k + i + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R W P) :
    P ⟨d, Host.addrOf (k + i)⟩ ∨ step1In Host.exe R W ⟨d, Host.addrOf (k + i)⟩ P := by
  rcases run1 (hf.get _ _ hd) h with ⟨-, -, h⟩ | h
  · exact .inl h
  · exact .inr (step1Acc_iff.mp h)

/-- **What `QuietOpen` allows an instruction of the window**, in the window's terms: `P` holds after it. -/
def Move (K : Ctx) (st : MachineState) (P : MachineState → Prop) : Prop :=
  AtDrain K st ∨
    step1In Host.exe (fun _ ↦ False) (fun _ ↦ False) st P ∨
    step1In Host.exe (InRange (gotAddr "syscall") 8) (InRange (K.F - 8#64) 8) st P ∨
    (∃ (t : Nat) (w : BitVec 64) (s : St) (x : Word), MemS K t w s st.data.dmem ∧ x.here s = true ∧ (∀ o, x = .slot o → o ∈ K.C.own) ∧
      step1In Host.exe (InRange (K.adr t x) x.size) (fun q ↦ x.rw K.C = true ∧ InRange (K.adr t x) x.size q) st P ∧
      (x = .gen ∨ x = .park → AtomicAt Host.exe [(K.adr t x, x.size)] st)) ∨
    ∃ t w s ret, AtSys K t w s ret st ∧ ∀ st', RetOf (fun m m' ↦ NoEffectPost K.N m m' ∧ m'.df = false) st.data st' → P st'

omit [Host] in
theorem allIn_imp {R W : BitVec 64 → Prop} {P Q : MachineState → Prop} (h : ∀ s, P s → Q s) {e : Effects} (he : AllIn R W P e) : AllIn R W Q e :=
  Kraken.Effects.allAcc_iff.mp (allAcc_imp h (Kraken.Effects.allAcc_iff.mpr he))

theorem Move.imp {st : MachineState} {P Q : MachineState → Prop} (h : ∀ s, P s → Q s) (hm : Move K st P) : Move K st Q := by
  rcases hm with hm | hm | hm | ⟨t, w, s, x, a, b, c, e, g⟩ | ⟨t, w, s, ret, a, b⟩
  · exact .inl hm
  · exact .inr (.inl (allIn_imp h hm))
  · exact .inr (.inr (.inl (allIn_imp h hm)))
  · exact .inr (.inr (.inr (.inl ⟨t, w, s, x, a, b, c, allIn_imp h e, g⟩)))
  · exact .inr (.inr (.inr (.inr ⟨t, w, s, ret, a, fun st' hr ↦ h _ (b st' hr)⟩)))

variable {fin : Vals} {hd : St} {M : Nat}

/-- The next states of a directive are states of the window with a smaller bound. -/
theorem Next.pos {n b : Nat} {outs : List (Nat × St)} (hok : ∀ y ∈ outs, ok K.C fin f hd n y = true) (hn : n + 1 ≤ M) {st : MachineState}
    (h : Next K k outs b st) : ∃ r' < 2 * (b * (M + 1) + (n + 1)) + 2, Pos K fin f k hd M r' st := by
  obtain ⟨y, hy, t', w', hpc, hs, hb⟩ := h
  refine ⟨_, ?_, .at (hok y hy) (by omega) hpc hs⟩
  have := Nat.mul_le_mul_right (M + 1) hb
  omega

omit [Host] in
theorem exits_done {C : Cert} {x : Exit} : exits C f i s x ≠ .done := by
  unfold exits
  split <;> first | (intro h; cases h; done) | (split <;> intro h <;> cases h)

omit [Host] in
theorem body_done {C : Cert} {ins : Instr} {o : Option (Word × Sym)} : body C f i s ins o ≠ .done := by
  unfold body
  repeat' split
  all_goals first | exact exits_done | exact nofun

omit [Host] in
theorem plain_done {C : Cert} {ins : Instr} : plain C f i s ins ≠ .done := by
  unfold plain
  split
  · exact nofun
  · exact body_done
  · exact body_done

omit [Host] in
theorem callSys_done {c : RelRegOrMem} : callSys i s c ≠ .done := by
  unfold callSys
  repeat' split
  all_goals exact nofun

omit [Host] in
theorem callDrain_next {C : Cert} {fin : Vals} {c : RelRegOrMem} (l : List (Nat × St)) : callDrain C fin s c ≠ .next l := by
  unfold callDrain
  repeat' split
  all_goals exact nofun

/-- A directive after which the check is done is `drain`'s call. -/
theorem drain_move (hf : Frag f k) (hK : K.Ok) {fin : Vals} (hst : step K.C fin f i s = .done) (hs : Sat K t w s d) (hV : View K fin (Host.addrOf (k + K.C.call + 1)))
    {P : MachineState → Prop} (hP : ∀ st', AtDrain K st' → P st') : Move K ⟨d, Host.addrOf (k + i)⟩ P := by
  unfold step at hst
  split at hst
  · cases hst
  · split at hst <;> cases hst
  · rename_i c hfi
    split at hst
    · rename_i hi
      subst hi
      rcases go hf hfi (drain_ok hK hst hs hV) with h | h
      · exact .inl h
      · refine .inr (.inr (.inl (allIn_imp hP ?_)))
        exact Kraken.Effects.allAcc_iff.mp ((Kraken.Effects.allAcc_iff.mpr h).mono (fun _ h ↦ h.elim) fun _ h ↦ h)
    · exact absurd hst callSys_done
  · exact absurd hst plain_done
  · cases hst

/-- Any other directive: the site is at a next state at once, or moves to one. -/
theorem next_move (hf : Frag f k) (hK : K.Ok) {fin : Vals} {outs : List (Nat × St)} (hst : step K.C fin f i s = .next outs) (h4 : Sat K t w s d)
    {P : MachineState → Prop} (next : ∀ {st'}, Next K k outs (bud K.T t s.ph) st' → P st')
    (sys : ∀ {st'}, outs = [(i + 1, s.woke)] → AtSys K t w s (Host.addrOf (k + i + 1)) st' → P st') :
    P ⟨d, Host.addrOf (k + i)⟩ ∨ Move K ⟨d, Host.addrOf (k + i)⟩ P := by
  have stay : outs = [(i + 1, s)] → Next K k outs (bud K.T t s.ph) ⟨d, Host.addrOf (k + i + 1)⟩ := fun e ↦
    ⟨(i + 1, s), by rw [e]; exact List.mem_singleton_self _, t, w, congrArg Host.addrOf (Nat.add_assoc k i 1), h4, Nat.le_refl _⟩
  unfold step at hst
  split at hst
  · rename_i l hfi
    cases hst
    have hrun : (Directive.interp (.label l) d ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (k + i + 1)⟩)
        (fun a s' ↦ .done ⟨s', a⟩)).AllAcc (fun _ ↦ False) (fun _ ↦ False) (Next K k [(i + 1, s)] (bud K.T t s.ph)) := by
      simp only [Directive.interp]
      exact stay rfl
    rcases go hf hfi hrun with h | h
    · exact .inl (next h)
    · exact .inr (.inr (.inl (allIn_imp (fun _ ↦ next) h)))
  · rename_i a p hfi
    split at hst
    · rename_i hp
      cases hst
      subst hp
      have hrun : (Directive.interp (.align a (some 0x90)) d ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (k + i + 1)⟩)
          (fun a s' ↦ .done ⟨s', a⟩)).AllAcc (fun _ ↦ False) (fun _ ↦ False) (Next K k [(i + 1, s)] (bud K.T t s.ph)) := by
        simp only [Directive.interp]
        split
        · exact stay rfl
        · split
          · exact stay rfl
          · exact stay rfl
      rcases go hf hfi hrun with h | h
      · exact .inl (next h)
      · exact .inr (.inr (.inl (allIn_imp (fun _ ↦ next) h)))
    · cases hst
  · rename_i c hfi
    split at hst
    · exact absurd hst (callDrain_next _)
    · obtain ⟨rfl, hrun⟩ := sys_ok hK hst h4
      rcases go hf hfi hrun with h | h
      · exact .inl (sys rfl h)
      · exact .inr (.inr (.inr (.inl (allIn_imp (fun _ ↦ sys rfl) h))))
  · rename_i ins _ hfi
    rcases plain_ok hf hK hst h4 with hrun | ⟨x, a1, a2, hrun, a3⟩
    · rcases go hf hfi hrun with h | h
      · exact .inl (next h)
      · exact .inr (.inr (.inl (allIn_imp (fun _ ↦ next) h)))
    · rcases go hf hfi hrun with h | h
      · exact .inl (next h)
      · have hpr := hf.get _ _ hfi
        exact .inr (.inr (.inr (.inr (.inl ⟨t, w, s, x, h4.mem, a1, a2, allIn_imp (fun _ ↦ next) h, fun hx ↦
          ⟨k + i, ins, Host.layout.size (k + i), by rw [Host.exe_getElem?, hpr]; rfl, instr_size_pos hpr, rfl, _, List.mem_singleton_self _, a3 hx⟩⟩))))
  · cases hst

/-- **From each state of the window the site's next instruction is one that `QuietOpen` allows, and leads to a state with a smaller bound.** -/
theorem Pos.move (hf : Frag f k) (hK : K.Ok) (hh : hd.isHead K.C = true) (hhd : ok K.C fin f hd M (K.C.head, hd) = true)
    (hV : View K fin (Host.addrOf (k + K.C.call + 1))) {r : Nat} {st : MachineState} (h : Pos K fin f k hd M r st) :
    Move K st fun st' ↦ ∃ r' < r, Pos K fin f k hd M r' st' := by
  induction r using Nat.strongRecOn generalizing st with
  | ind r ih =>
    -- A state with a smaller bound at the same place.
    have again : (∃ r' < r, Pos K fin f k hd M r' st) → Move K st fun st' ↦ ∃ r' < r, Pos K fin f k hd M r' st' := fun ⟨r', hr, hp⟩ ↦
      (ih r' hr hp).imp fun _ ⟨r2, h2, hp2⟩ ↦ ⟨r2, Nat.lt_trans h2 hr, hp2⟩
    cases h with
    | drain h => exact .inl h
    | @sys _ n i t w s h1 h2 h3 =>
      refine .inr (.inr (.inr (.inr ⟨t, w, s, _, h3, fun st' hr ↦ ?_⟩)))
      obtain ⟨hpc, hs⟩ := h3.back hK (Nat.le_refl _) hr
      exact ⟨_, Nat.lt_succ_self _, .at (s := s.woke) h1 h2 hpc hs⟩
    | @«at» _ n i t w s h1 h2 h3 h4 =>
      obtain ⟨d, pc⟩ := st
      cases h3
      cases n with
      | zero => cases h1
      | succ n =>
        unfold ok at h1
        have h5 := (Bool.and_eq_true_iff.mp h1).2
        clear h1
        by_cases hc : i = K.C.head ∧ s.ph ≠ .loop
        · -- The loop's cut.
          rw [ite_eq_left hc] at h5
          obtain ⟨rfl, hc⟩ := hc
          have hT := hK.two
          have cut : ∀ {t0 : Nat} {e : Sym}, meets e s hd = true → e.eval (K.E t w) = BitVec.ofNat 64 t0 → t0 + 1 < K.T → K.T - t0 + 1 ≤ bud K.T t s.ph →
              ∃ r' < 2 * (bud K.T t s.ph * (M + 1) + (n + 1)) + 2, Pos K fin f k hd M r' ⟨d, Host.addrOf (k + K.C.head)⟩ := by
            intro t0 e hm he ht hb
            refine ⟨_, ?_, .at hhd (Nat.le_refl _) rfl (meets_ok hm hh h4 he ht)⟩
            have hp : hd.ph = .loop := by
              unfold St.isHead at hh
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
              exact hh.2
            rw [hp]
            have := Nat.mul_le_mul_right (M + 1) hb
            show 2 * ((K.T - t0) * (M + 1) + M) + 2 < _
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          have hph : s.ph = .pre ∨ s.ph = .round ∨ s.ph = .loop ∨ s.ph = .post := by cases s.ph <;> simp
          rcases hph with hp | hp | hp | hp
          · rw [hp] at h5
            exact again (cut (t0 := 0) (e := .lit 0) h5 (by first | rfl | simp only [Sym.eval]) (by omega) (by rw [hp]; show _ ≤ K.T + 1; omega))
          · rw [hp] at h5
            exact again (cut (t0 := t) (e := .var 4) h5 (by first | rfl | simp only [Sym.eval]) (h4.mem.cut (.inr hp)) (by rw [hp]; exact Nat.le_refl _))
          · exact absurd hp hc
          · rw [hp] at h5
            exact absurd (show false = true from h5) (by decide)
        · rw [ite_eq_right hc] at h5
          cases hst : step K.C fin f i s with
          | done => exact drain_move hf hK hst h4 hV fun st' h' ↦ ⟨0, by omega, .drain h'⟩
          | next outs =>
            rw [hst] at h5
            have h5 : outs.all (ok K.C fin f hd n) = true := h5
            have hall := List.all_eq_true.mp h5
            have hsys : outs = [(i + 1, s.woke)] → ok K.C fin f hd n (i + 1, s.woke) = true := fun e ↦ hall (i + 1, s.woke) (by rw [e]; exact List.mem_singleton_self _)
            rcases next_move hf hK hst h4 (P := fun st' ↦ ∃ r' < 2 * (bud K.T t s.ph * (M + 1) + (n + 1)) + 2, Pos K fin f k hd M r' st')
              (fun h ↦ h.pos hall h2)
              (fun e h ↦ ⟨2 * (bud K.T t s.ph * (M + 1) + n) + 3, by omega, .sys (i := i + 1) (hsys e) (Nat.le_of_succ_le h2) h⟩) with h | h
            · exact again h
            · exact h
          | bad =>
            rw [hst] at h5
            exact absurd (show false = true from h5) (by decide)

/-! ## The opening -/

omit [Host] in
/-- A store of a literal reads nothing. -/
theorem mov_acc [Kraken.Labels] {e : AddrExpr} {c : ConstExpr} {d : MachineData} {p : Std.Rco Int64} {R W : BitVec 64 → Prop} {P : MachineState → Prop}
    (h : (Directive.interp (.instr (.regular .W64 .W64 (.mov (.mem e) (.imm c)))) d p (fun s' ↦ .done ⟨s', p.upper⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R W P)
    (hw : ∀ j < 8, W (operandAddr .W64 e d.regs p + BitVec.ofNat 64 j)) :
    (Directive.interp (.instr (.regular .W64 .W64 (.mov (.mem e) (.imm c)))) d p (fun s' ↦ .done ⟨s', p.upper⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc
      (fun _ ↦ False) W P := by
  have st : ∀ (A : BitVec 64) (v : BitVec 64), A = operandAddr .W64 e d.regs p → (d.store A (w := .W64) v (fun s' ↦ .done ⟨s', p.upper⟩)).AllAcc R W P →
      (d.store A (w := .W64) v (fun s' ↦ .done ⟨s', p.upper⟩)).AllAcc (fun _ ↦ False) W P := by
    intro A v hA h
    unfold MachineData.store at h ⊢
    refine Kraken.Effects.AllAcc.write (n := 8) (by rw [hA]; exact hw) ?_
    have h := req_okw h
    revert h
    split <;> exact id
  exact st _ _ rfl h

/-- **The opening stores 0 to `Pool::entry`**, and the check's state after it holds. -/
theorem opening_ok (hf : Frag f k) (hK : K.Ok) {s1 : St} (h : opening f i s = some s1) (hp : s.ph = .pre) (hs : Sat K t w s d) :
    s1.ph = .pre ∧ step1In Host.exe (fun _ ↦ False) (InRange (K.p + BitVec.ofNat 64 256) 8) ⟨d, Host.addrOf (k + i)⟩ fun st ↦
      WordAt st.data.dmem (K.p + BitVec.ofNat 64 256) 8 0 ∧ st.pc = Host.addrOf (k + (i + 1)) ∧ Sat K t w s1 st.data := by
  unfold opening at h
  split at h
  rotate_left
  · cases h
  rename_i e c hfi
  split at h
  rotate_left
  · cases h
  rename_i a ha
  split at h
  rotate_left
  · cases h
  rename_i hform
  split at h
  rotate_left
  · cases h
  rename_i S hst
  split at h
  rotate_left
  · cases h
  rename_i v hmem
  split at h
  rotate_left
  · cases h
  rename_i hv
  cases h
  refine ⟨hp, ?_⟩
  have hpool := hK.pool
  unfold poolBytes at hpool
  have hn : (K.p + BitVec.ofNat 64 256).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hin : ∀ q, InRange (K.p + BitVec.ofNat 64 256) 8 q → K.In .pool q := fun q hq ↦ by
    show InRange K.p poolBytes q
    unfold InRange poolBytes at *
    bv_omega
  have hae : ∀ E : Env, E.vars = K.v t w → a.eval E = K.p + BitVec.ofNat 64 256 := fun E hE ↦ by
    rw [eval_of_form hform]
    unfold entrySym
    simp only [Sym.eval, add_apply]
    rw [hE]
    rfl
  have hE : (K.env t w d [(K.p + BitVec.ofNat 64 256, 8)] [] 0#64).vars = K.v t w := rfl
  have hm : Match (K.env t w d [(K.p + BitVec.ofNat 64 256, 8)] [] 0#64) (mk s [8] [] [] [(a, 0, 0)] []) d := by
    refine match_mk hs.regs ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩ nofun
    show a.eval _ = K.p + BitVec.ofNat 64 256 + BitVec.ofInt 64 0
    rw [hae _ hE, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hwf := wf_one (K := K) (t := t) (w := w) (d := d) hn (fun j hj ↦ hs.mem.mem.map .pool _ (hin _ (inRange_at hj (by decide)))) [] 0#64
  have hr := (instr_ok ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm hst nofun).mono (Wr' := InRange (K.p + BitVec.ofNat 64 256) 8) (fun _ h ↦ h) fun q hq ↦ by
    obtain ⟨r, b, n, hr, -, j, hj, rfl⟩ := hq
    obtain ⟨-, rfl, rfl⟩ := one_region hr
    exact inRange_at hj (by decide)
  have hm0 : Match (K.env t w d [] [] 0#64) (mk s [] [] [] [] []) d := match_mk hs.regs trivial trivial trivial nofun
  have haddr : operandAddr .W64 e d.regs ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ = K.p + BitVec.ofNat 64 256 := Eq.trans (hm0.addr ha _) (hae _ rfl)
  have hr' := mov_acc hr fun j hj ↦ by rw [haddr]; exact inRange_at hj (by decide)
  have hend : ∀ st, (Match (K.env t w d [(K.p + BitVec.ofNat 64 256, 8)] [] 0#64) S st.data ∧
      PcOk (K.env t w d [(K.p + BitVec.ofNat 64 256, 8)] [] 0#64) .fall (Host.addrOf (k + i + 1)) st) →
      WordAt st.data.dmem (K.p + BitVec.ofNat 64 256) 8 0 ∧ st.pc = Host.addrOf (k + (i + 1)) ∧ Sat K t w (s.upd S) st.data := by
    rintro st ⟨hm', hpc⟩
    have hnew : Bytes st.data.dmem (K.p + BitVec.ofNat 64 256) 8 0#64 := fun j hj ↦ by
      have := at_one hm' hj
      rw [hmem] at this
      refine this.trans ?_
      have hf : findWrite 0 j [⟨0, 0, 8, v⟩] = some (v, j) := by simp [findWrite, hj]
      unfold memByte
      rw [hf]
      show some (byteOf (v.eval _) j) = _
      rw [eval_of_form hv]
      simp only [Sym.eval]
    have hoff : ∀ q, ¬ InRange (K.p + BitVec.ofNat 64 256) 8 q → st.data.dmem.get? q = d.dmem.get? q := fun q hq ↦ off_one hn hm' hq
    have hz : ∀ z q, z ≠ .pool → K.In z q → st.data.dmem.get? q = d.dmem.get? q := fun z q hz hq ↦ hoff q fun hq' ↦ hz (hK.excl _ _ q hq (hin q hq'))
    have hT : 24 * K.T ≤ 2 ^ 64 := by have := hK.arr; omega
    refine ⟨hnew.wordAt (v := 0#64) (by decide), hpc, ⟨upd_ok hE hm', ?_, hm'.df.trans hs.df⟩⟩
    refine ⟨fun x hx ↦ ?_, ⟨hs.mem.gen.1, hs.mem.gen.2.congr fun j hj ↦ hoff _ ?_⟩, hs.mem.mem.frame (fun q hq ↦ ?_) (fun q hq ↦ hoff q ?_)
      (fun q ↦ hz _ q nofun) (fun q ↦ hz _ q nofun) hT, fun _ h' ↦ ?_, fun h' ↦ ?_, hs.mem.w32, fun h' ↦ ?_⟩
    · obtain ⟨a, b, c⟩ := hs.mem.slots x hx
      exact ⟨a, b, c.congr fun j hj ↦ hz .own _ nofun ⟨x.1, b, inRange_at hj (by decide)⟩⟩
    · have : InRange K.p 8 (K.p + BitVec.ofNat 64 j) := inRange_at hj (by decide)
      unfold InRange at *
      bv_omega
    · by_cases hq' : InRange (K.p + BitVec.ofNat 64 256) 8 q
      · have := hnew _ hq'
        rw [at_off] at this
        rw [this]
        rfl
      · rw [hoff q hq']
        exact hq
    · unfold InRange at *
      bv_omega
    · rw [show (s.upd S).ph = s.ph from rfl, hp] at h'; cases h'
    · rw [show (s.upd S).ph = s.ph from rfl, hp] at h'; rcases h' with h' | h' <;> cases h'
    · rw [show (s.upd S).ph = s.ph from rfl, hp] at h'; cases h'
  rcases go hf hfi (allAcc_imp hend hr') with h | h
  · -- An instruction is not empty.
    have hpr := hf.get _ _ hfi
    rcases run1 hpr (allAcc_imp hend hr') with ⟨h0, -⟩ | h'
    · exact absurd h0 (Nat.ne_of_gt (instr_size_pos hpr))
    · exact step1Acc_iff.mp h'
  · exact h

/-! ## `QuietOpen` -/

/-- **At `drain`'s entry with the call's RSP the site is at its call**: a state before it has the frame's RSP, and a futex wake has 202 in RDI, which is no `Pool`'s address (`hp`). -/
theorem Pos.last (hp : K.p ≠ 202#64) {r : Nat} {st : MachineState} (h : Pos K fin f k hd M r st)
    (hsp : rspOf st.data = K.F - 8#64) (hdi : reg st.data .rdi = K.p) : AtDrain K st := by
  cases h with
  | drain h => exact h
  | sys _ _ h => exact absurd (hdi.symm.trans h.rdi) hp
  | @«at» _ n i t w s h1 _ _ h4 =>
    exfalso
    cases n with
    | zero => cases h1
    | succ n =>
      unfold ok at h1
      have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1
      obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.1 h1
      have hr := lookup_of_allOf (P := fun r v ↦ st.data.regs.get64 r = v.eval (K.E t w)) (fun _ _ ↦ Reg64.eq_of_beq)
        (Cfg.allOf_of_forall fun y hy ↦ (h4.regs.regs y hy).2) hv
      rw [eval_of_form he] at hr
      have hF : rspOf st.data = K.F := hr.trans (by simp only [Sym.eval]; rfl)
      rw [hF] at hsp
      bv_omega

omit [Host] in
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ m, m < n ∧ P m
    · obtain ⟨m, hlt, hp⟩ := hm
      exact ih m hlt hp
    · exact ⟨n, hn, fun m hp ↦ Nat.le_of_not_lt fun hlt ↦ hm ⟨m, hlt, hp⟩⟩

open Classical in
/-- The bound of a state: the least one that the check gives. -/
noncomputable def bound (K : Ctx) (fin : Vals) (f : List Directive) (k : Nat) (hd : St) (M : Nat) (st : MachineState) : Nat :=
  if h : ∃ r, Pos K fin f k hd M r st then Classical.choose (exists_least h) else 0

theorem bound_le {r : Nat} {st : MachineState} (h : Pos K fin f k hd M r st) : bound K fin f k hd M st ≤ r := by
  classical
  unfold bound
  rw [dite_eq_left ⟨r, h⟩]
  exact (Classical.choose_spec (exists_least ⟨r, h⟩)).2 r h

theorem bound_pos {st : MachineState} (h : ∃ r, Pos K fin f k hd M r st) : Pos K fin f k hd M (bound K fin f k hd M st) st := by
  classical
  unfold bound
  rw [dite_eq_left h]
  exact (Classical.choose_spec (exists_least h)).1

/-- **`QuietOpen` from the check of the site's code.** `K` is the site at the opening `o`, `m` the view of the call. The site's `slot`s are at least those that the window only reads; its `priv` are those that the
window writes. `shut`, `same`, `mapped`, `woken` are the contract's clauses on `o` and `m`, which speak of no code;
`hal` is `PoolThere.align`. -/
theorem quietOpen_of (hf : Frag f k) (hK : K.Ok) {rt : Runtime} {S i : Nat} {s : St} {σ : RtState} {slot priv : BitVec 64 → Prop} {o : MachineState} {m : MachineData}
    (hc : check K.C fin f hd M i s = true) (hpc : o.pc = Host.addrOf (k + i)) (hs : Sat K 0 1#64 s o.data)
    (hm : K.m = m) (hp : reg m .rdi = K.p) (hsp : rspOf m = K.F - 8#64) (hthr : K.thr = σ.thr) (hN : K.N = S + drainFrame) (hbud : rt.budget ≤ S + drainFrame)
    (hV : View K fin (Host.addrOf (k + K.C.call + 1))) (hal : (reg m .rdi).toNat % 128 = 0)
    (hslot : ∀ q, (∃ o ∈ K.C.rd, InRange (K.F + BitVec.ofNat 64 o) 8 q) → slot q) (hpriv : ∀ q, priv q ↔ ∃ o ∈ K.C.wr, InRange (K.F + BitVec.ofNat 64 o) 8 q)
    (shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 v)
    (same : ∀ q, ¬ priv q → ¬ scratchRet m (S + drainFrame) q → ¬ InRange (reg m .rdi) 8 q →
      ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → (∀ i, 0 < i → i < K.T → WordAt o.data.dmem (onceAddr K.wp i) 4 0 →
        ¬ InRange (parkerOf o.data.dmem K.wp i) 4 q) → m.dmem.get? q = o.data.dmem.get? q)
    (mapped : ∀ q, (m.dmem.get? q).isSome → (o.data.dmem.get? q).isSome) (woken : Woken K.T K.wp σ.thr m.dmem o.data.dmem) :
    QuietOpen Host.exe rt S K.T K.wp σ slot priv o m (fun st ↦ ∃ r, Pos K fin f k hd M r st) (bound K fin f k hd M) := by
  unfold check at hc
  split at hc
  rotate_left
  · cases hc
  rename_i s1 hop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hh, h1⟩, hhd⟩, hph⟩ := hc
  obtain ⟨-, hopen⟩ := opening_ok hf hK hop hph hs
  have hstk : ∀ q, scratchRet m (S + drainFrame) q ↔ K.In .stk q := fun q ↦ by
    show InRange (rspOf m - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q ↔ InRange (K.F - 8#64 - BitVec.ofNat 64 K.N) (K.N + 8) q
    rw [hsp, hN]
  have hown : ∀ q, K.In .own q → slot q ∨ priv q := by
    rintro q ⟨o, ho, hq⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact .inl (hslot q ⟨o, ho, hq⟩)
    · exact .inr ((hpriv q).2 ⟨o, ho, hq⟩)
  have hgot : ∀ q, InRange (gotAddr "syscall") 8 q → ¬ GotApart q 1 := fun q hq ha ↦ by
    refine ha "syscall" (by simp [runtimeSyms]) (q - gotAddr "syscall").toNat hq ?_
    rw [at_off]
    simp [InRange]
  have small : ∀ {st st' : MachineState}, (∃ r' < bound K fin f k hd M st, Pos K fin f k hd M r' st') →
      (∃ r, Pos K fin f k hd M r st') ∧ bound K fin f k hd M st' < bound K fin f k hd M st := fun ⟨r', h1, h2⟩ ↦
    ⟨⟨r', h2⟩, Nat.lt_of_le_of_lt (bound_le h2) h1⟩
  refine ⟨shut, ?_, same, mapped, woken, ?_, ?_, ?_⟩
  · obtain ⟨d, pc⟩ := o
    cases hpc
    rw [hp]
    exact allIn_imp (fun st h ↦ ⟨h.1, _, .at h1 (Nat.le_refl _) h.2.1 h.2.2⟩) hopen
  · rintro st d hj ho
    rw [hp, ← hthr] at ho
    have hkeep : Kept' K (fun q ↦ slot q ∨ priv q ∨ scratchRet m (S + drainFrame) q ∨ InRange K.p 8 q ∨
        InRange (K.p + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1) :=
      ⟨fun q hq ↦ (hown q hq).elim .inl fun h ↦ .inr (.inl h), fun q hq ↦ .inr (.inr (.inl ((hstk q).2 hq))), fun q hq ↦ .inr (.inr (.inr (.inl hq))),
        fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq)))), fun q hq ↦ .inr (.inr (.inr (.inr (.inr (hgot q hq)))))⟩
    have h' := (bound_pos hj).others hK hkeep ho
    exact ⟨⟨_, h'⟩, bound_le h'⟩
  · intro st hj
    rcases (bound_pos hj).move hf hK hh hhd hV with h | h | h | ⟨t, w, s', x, hs', hx, hxo, h, hat⟩ | ⟨t, w, s', ret, h, hr⟩
    · exact .inl ⟨h.pc, h.rsp.trans hsp.symm, h.rdi.trans hp.symm⟩
    · refine .inr (.inl ⟨_, ⟨0, by have := hK.two; omega, .inl rfl⟩, ?_⟩)
      exact allIn_imp (fun _ ↦ small) (Kraken.Effects.allAcc_iff.mp ((Kraken.Effects.allAcc_iff.mpr h).mono (fun _ h ↦ h.elim) fun _ h ↦ h.elim))
    · refine .inr (.inl ⟨_, ⟨0, by have := hK.two; omega, .inl rfl⟩, ?_⟩)
      refine allIn_imp (fun _ ↦ small) (Kraken.Effects.allAcc_iff.mp ((Kraken.Effects.allAcc_iff.mpr h).mono (fun q hq ↦ ?_) fun q hq ↦ ?_))
      · exact .inr (.inr (.inr (.inl (hgot q hq))))
      · rw [hsp]; exact .inr hq
    · -- A word.
      have loop : s'.ph = .loop → t + 1 < K.T := fun h ↦ hs'.cut (.inl h)
      have hT := hK.two
      -- A plain access with `a` for the worker's word.
      have pl : ∀ (a : BitVec 64 × Nat), (∃ i < K.T, a = (K.wp + BitVec.ofNat 64 (workerBytes * i + workerThread), 8) ∨ a = (onceAddr K.wp i, 4) ∨
            a = (K.wp + BitVec.ofNat 64 (workerBytes * i + workerParked), 1)) →
          (∀ q, InRange (K.adr t x) x.size q → slot q ∨ priv q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1 ∨ InRange a.1 a.2 q) →
          (∀ q, x.rw K.C = true → InRange (K.adr t x) x.size q → priv q) →
          ∃ a : BitVec 64 × Nat, (∃ i < K.T, a = (K.wp + BitVec.ofNat 64 (workerBytes * i + workerThread), 8) ∨ a = (onceAddr K.wp i, 4) ∨
            a = (K.wp + BitVec.ofNat 64 (workerBytes * i + workerParked), 1)) ∧
            step1In Host.exe (fun q ↦ slot q ∨ priv q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1 ∨ InRange a.1 a.2 q)
              (fun q ↦ priv q ∨ InRange (rspOf m) 8 q) st fun st' ↦ (∃ r, Pos K fin f k hd M r st') ∧ bound K fin f k hd M st' < bound K fin f k hd M st := fun a ha hr hw ↦
        ⟨a, ha, allIn_imp (fun _ ↦ small) (Kraken.Effects.allAcc_iff.mp ((Kraken.Effects.allAcc_iff.mpr h).mono hr fun q hq ↦ .inl (hw q hq.1 hq.2)))⟩
      have h0 : ∃ i < K.T, (K.wp + BitVec.ofNat 64 (workerBytes * 0 + workerThread), 8) = (K.wp + BitVec.ofNat 64 (workerBytes * i + workerThread), 8) ∨
          (K.wp + BitVec.ofNat 64 (workerBytes * 0 + workerThread), 8) = (onceAddr K.wp i, 4) ∨
            (K.wp + BitVec.ofNat 64 (workerBytes * 0 + workerThread), 8) = (K.wp + BitVec.ofNat 64 (workerBytes * i + workerParked), 1) := ⟨0, by omega, .inl rfl⟩
      cases x with
      | gen =>
        refine .inr (.inr (.inl ⟨(K.p, 8), .inl (by rw [hp]), hat (.inl rfl), ?_⟩))
        exact allIn_imp (fun _ ↦ small) (Kraken.Effects.allAcc_iff.mp ((Kraken.Effects.allAcc_iff.mpr h).mono (fun _ h ↦ h) fun _ h ↦ h.2))
      | park =>
        simp only [Word.here, Bool.and_eq_true, decide_eq_true_eq] at hx
        have ht := loop hx.1
        have hst := hs'.started hx.2 hx.1
        have hpk : parkerOf st.data.dmem K.wp (t + 1) = K.adr t .park := by
          show threadOf st.data.dmem K.wp (t + 1) + BitVec.ofNat 64 threadParker = K.thr (t + 1) + BitVec.ofNat 64 40
          rw [thr_of_bytes (hs'.mem.hdl (t + 1) (Nat.succ_pos _) ht hst)]
          rfl
        refine .inr (.inr (.inl ⟨(K.adr t .park, 4), .inr ⟨t + 1, Nat.succ_pos _, ht, hst, by rw [hpk]⟩, hat (.inr rfl), ?_⟩))
        exact allIn_imp (fun _ ↦ small) (Kraken.Effects.allAcc_iff.mp ((Kraken.Effects.allAcc_iff.mpr h).mono (fun _ h ↦ h) fun _ h ↦ h.2))
      | wp =>
        refine .inr (.inl (pl _ h0 (fun q hq ↦ .inr (.inr (.inl ?_))) nofun))
        rw [hp]
        have hq : InRange (K.p + BitVec.ofNat 64 576) 8 q := hq
        show InRange (K.p + BitVec.ofNat 64 576) 16 q
        unfold InRange at *
        omega
      | len =>
        refine .inr (.inl (pl _ h0 (fun q hq ↦ .inr (.inr (.inl ?_))) nofun))
        rw [hp]
        have hq : InRange (K.p + BitVec.ofNat 64 584) 8 q := hq
        show InRange (K.p + BitVec.ofNat 64 576) 16 q
        unfold InRange at *
        bv_omega
      | hdl =>
        simp only [Word.here, Bool.and_eq_true, decide_eq_true_eq] at hx
        exact .inr (.inl (pl (K.adr t .hdl, 8) ⟨t + 1, loop hx.1, .inl rfl⟩ (fun q hq ↦ .inr (.inr (.inr (.inr hq)))) nofun))
      | once =>
        simp only [Word.here, decide_eq_true_eq] at hx
        exact .inr (.inl (pl (K.adr t .once, 4) ⟨t + 1, loop hx, .inr (.inl rfl)⟩ (fun q hq ↦ .inr (.inr (.inr (.inr hq)))) nofun))
      | flag =>
        simp only [Word.here, decide_eq_true_eq] at hx
        exact .inr (.inl (pl (K.adr t .flag, 1) ⟨t + 1, loop hx, .inr (.inr rfl)⟩ (fun q hq ↦ .inr (.inr (.inr (.inr hq)))) nofun))
      | got => exact .inr (.inl (pl _ h0 (fun q hq ↦ .inr (.inr (.inr (.inl (hgot q hq))))) nofun))
      | slot n =>
        refine .inr (.inl (pl _ h0 (fun q hq ↦ (hown q ⟨n, hxo n rfl, hq⟩).elim .inl fun h ↦ .inr (.inl h)) fun q hr hq ↦ (hpriv q).2 ⟨n, ?_, hq⟩))
        exact List.contains_iff_mem.1 hr
    · -- The futex wake.
      refine .inr (.inr (.inr ⟨S + drainFrame, hbud, Nat.le_refl _, h.rsp.trans hsp.symm, h.pc, ⟨⟨?_, ?_, fun j hj ↦ ?_⟩, ?_, .inr ?_⟩, h.df, fun st' hr' ↦ small (hr st' (hN ▸ hr'))⟩))
      · rw [h.rsp, ← hN]
        have := hK.stk
        have := K.F.isLt
        bv_omega
      · rw [h.rsp]
        exact slot_nw hK
      · refine h.mem.mem.map .stk _ ((hstk _).1 ?_)
        show InRange (rspOf m - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) _
        rw [h.rsp, hsp]
        exact inRange_at hj (by rw [← hN]; have := hK.stk; have := K.F.isLt; omega)
      · rw [h.rdi]; rfl
      · rw [h.rdx]; rfl
  · intro st hj _ hspd hdi
    have hp202 : K.p ≠ 202#64 := fun e ↦ by
      rw [hp, e] at hal
      exact absurd hal (by decide)
    have h := (bound_pos hj).last hp202 (hspd.trans hsp) (hdi.trans hp)
    refine ⟨h.df, fun q hq ↦ ?_⟩
    rw [← hm]
    refine h.mem q ?_
    rcases hq with hq | hq | hq
    · exact .inl ((hpriv q).1 hq)
    · rw [hsp] at hq; exact .inr (.inl hq)
    · rw [hp] at hq; exact .inr (.inr hq)

/-- **At `drain`'s call the callee-saved registers are the view's**: the premise `hJ` of `Quiet.quietWait_of`. -/
theorem saved_of (hp : (reg K.m .rdi).toNat % 128 = 0) (hdi : reg K.m .rdi = K.p) (hsp : rspOf K.m = K.F - 8#64) (st : MachineState)
    (hj : ∃ r, Pos K fin f k hd M r st) (_ : st.pc = Kraken.label! drainLabel) (h1 : rspOf st.data = rspOf K.m) (h2 : reg st.data .rdi = K.p) :
    ∀ g, calleeSaved g = true → st.data.regs.get64 g = K.m.regs.get64 g := by
  obtain ⟨r, hr⟩ := hj
  have h := hr.last (fun e ↦ by rw [hdi, e] at hp; exact absurd hp (by decide)) (h1.trans hsp) h2
  exact fun g hg ↦ h.saved g (NativeRustcX64.calleeSaved_mem hg)

end

end

end ProverAsm.Runtime.Open
