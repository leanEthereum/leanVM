module

public import X86.Cfg.ConcLiftSStore

/-!
# Every instruction the executor steps: its named stores covered

`stepD_cov`: where `stepD` steps an instruction from a state matching `m`, every byte `Conc.instrStores` lists for
it at `m`'s registers is covered by the writes of the state after it. By cases on the operation: an operation with
no memory destination names none; one the executor does not step is vacuous; the others store through
`writeDst`, `vwrite` or `vwriteA` at their destination (`writeDst_cov`, `vwrite_cov`), `push` and `call` below RSP,
`pop` at its destination after RSP moves.
-/

namespace X86.Sym

open X86.Conc

@[expose] public section

variable [XHostV] {env : Env} {S S' : SState} {m : MachineData}

/-- Every result of `o` covers the `n` bytes at `A`. -/
def CovO (env : Env) (A : BitVec 64) (n : Nat) (o : Option (SState × Exit)) : Prop :=
  ∀ b, o = some b → Covers env b.1 A n

section
variable {A : BitVec 64} {n : Nat}

omit [XHostV] in
theorem covO_bind {α : Type} {o : Option α} {f : α → Option (SState × Exit)}
    (h : ∀ a, o = some a → CovO env A n (f a)) : CovO env A n (o >>= f) := fun b hb ↦ by
  obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.mp hb
  exact h a ha b hf

omit [XHostV] in
theorem covO_wd {o : Option SState} {f : SState → Option (SState × Exit)}
    (ho : ∀ S1, o = some S1 → Covers env S1 A n) (hf : ∀ S1, Covers env S1 A n → CovO env A n (f S1)) :
    CovO env A n (o >>= f) :=
  covO_bind fun S1 h ↦ hf S1 (ho S1 h)

omit [XHostV] in
theorem covO_some {S1 : SState} {e : Exit} (h : Covers env S1 A n) : CovO env A n (some (S1, e)) :=
  fun _ hb ↦ by cases hb; exact h

omit [XHostV] in
theorem Covers.setFlags {S1 : SState} (h : Covers env S1 A n) (f : SFlags) : Covers env (S1.setFlags f) A n := h

omit [XHostV] in
theorem nil_cov {L : List (BitVec 64 × Nat)} (hL : L = []) : ∀ r ∈ L, Covers env S' r.1 r.2 := by
  subst hL
  intro _ h
  cases h

omit [XHostV] in
theorem cov_one {L : List (BitVec 64 × Nat)} {o : Option (SState × Exit)} {x : Exit} (hL : L = [(A, n)])
    (hc : CovO env A n o) (h : o = some (S', x)) : ∀ r ∈ L, Covers env S' r.1 r.2 := by
  subst hL
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  exact hc _ h

end

/-- **A vector store to a memory destination covers its bytes.** -/
theorem vwrite_cov (hm : Match env S m) (hwf : env.WF) {w : AvxWidth} {a : AddrExpr} {u : VSym}
    (h : S.vwrite (.mem a : AvxDst w) u = some S') (q : Std.Rco Int64) :
    Covers env S' (memAddr .W64 a m.regs q) w.bytes := by
  simp only [SState.vwrite, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hs⟩ := h
  unfold memAddr
  rw [hm.addr hx q]
  exact vstore_cov hm hwf hs

theorem vwriteA_cov (hm : Match env S m) (hwf : env.WF) {w : AvxWidth} {a : AddrExpr} {u : VSym}
    (h : S.vwriteA (.mem a : AvxDst w) u = some S') (q : Std.Rco Int64) :
    Covers env S' (memAddr .W64 a m.regs q) w.bytes := by
  simp only [SState.vwriteA, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hs⟩ := h
  split at hs
  · unfold memAddr
    rw [hm.addr hx q]
    exact vstore_cov hm hwf hs
  · cases hs

/-- Closes `CovO` of a step that stores once at a memory destination, through `writeDst`, `vwrite` or `vwriteA`. -/
syntax "cov_tac " term:max term:max term:max : tactic
macro_rules
  | `(tactic| cov_tac $hm $hwf $q) => `(tactic| repeat' (first
    | refine covO_wd (fun _ h1 ↦ writeDst_cov (Match.regsAt $hm) $hwf h1 $q) fun _ _ ↦ ?_
    | refine covO_wd (fun _ h1 ↦ writeDst_cov (Match.regsAt_flags $hm _) $hwf h1 $q) fun _ _ ↦ ?_
    | refine covO_wd (fun _ h1 ↦ vwrite_cov $hm $hwf h1 $q) fun _ _ ↦ ?_
    | refine covO_wd (fun _ h1 ↦ vwriteA_cov $hm $hwf h1 $q) fun _ _ ↦ ?_
    | exact covO_some ‹_›
    | exact covO_some (Covers.setFlags ‹_› _)
    | refine covO_bind fun _ _ ↦ ?_))

/-- A scalar operation's case: no memory destination, or a store `cov_tac` closes. -/
syntax "op_dst " ident term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| op_dst $d $hm $hwf $q $h) => `(tactic| (cases $d:ident <;> first
    | exact nil_cov rfl
    | exact cov_one rfl (by
        dsimp only [stepOp, Step.mov, Step.movx, Step.setcc, Step.add, Step.sub, Step.adc, Step.sbb, Step.logic,
          Step.inc, Step.dec, Step.neg, Step.not, Step.imul, Step.shift, Step.movbe, Option.getD_none,
          Option.getD_some]
        cov_tac $hm $hwf $q) $h))

/-- **A scalar instruction's named stores are covered.** -/
theorem stepOp_cov {w : Width} (op : Operation w) (hm : Match env S m) (hwf : env.WF) {x : Exit}
    (h : stepOp op S = some (S', x)) (q : Std.Rco Int64) :
    ∀ r ∈ instrStores (.regular .W64 w op) m.regs m.df q, Covers env S' r.1 r.2 := by
  cases op
  case mov d _ => op_dst d hm hwf q h
  case movsx d _ => op_dst d hm hwf q h
  case movzx d _ => op_dst d hm hwf q h
  case setcc _ d => op_dst d hm hwf q h
  case add d _ => op_dst d hm hwf q h
  case adc d _ => op_dst d hm hwf q h
  case sub d _ => op_dst d hm hwf q h
  case sbb d _ => op_dst d hm hwf q h
  case inc d => op_dst d hm hwf q h
  case dec d => op_dst d hm hwf q h
  case neg d => op_dst d hm hwf q h
  case and d _ => op_dst d hm hwf q h
  case not d => op_dst d hm hwf q h
  case or d _ => op_dst d hm hwf q h
  case xor d _ => op_dst d hm hwf q h
  case shl d _ => op_dst d hm hwf q h
  case shr d _ => op_dst d hm hwf q h
  case sar d _ => op_dst d hm hwf q h
  case rol d _ => op_dst d hm hwf q h
  case ror d _ => op_dst d hm hwf q h
  case movbe d _ => op_dst d hm hwf q h
  case imul d s1 _ =>
    cases d with
    | none => op_dst s1 hm hwf q h
    | some d => op_dst d hm hwf q h
  case shld d _ _ =>
    cases w <;> first | (simp [stepOp, Step.shiftD] at h; done) | (cases d <;> first
      | exact nil_cov rfl
      | exact cov_one rfl (by dsimp only [stepOp, Step.shiftD]; cov_tac hm hwf q) h)
  case shrd d _ _ =>
    cases w <;> first | (simp [stepOp, Step.shiftD] at h; done) | (cases d <;> first
      | exact nil_cov rfl
      | exact cov_one rfl (by dsimp only [stepOp, Step.shiftD]; cov_tac hm hwf q) h)
  case push src =>
    refine cov_one rfl ?_ h
    dsimp only [stepOp, Step.push]
    refine covO_bind fun _ _ ↦ covO_bind fun sp hsp ↦ covO_wd (fun _ h1 ↦ ?_) fun _ h2 ↦ covO_some h2
    have hv : (mkSub64 sp (.lit w.bytes)).eval env = m.regs.get64 .rsp - BitVec.ofNat 64 w.bytes := by
      rw [eval_mkSub64, ← hm.regs .rsp sp hsp]
      rfl
    have hc := storeAt_cov (hm.set64 .rsp (v := some (mkSub64 sp (.lit w.bytes)))
      (x := m.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) fun _ hu ↦ by cases hu; exact hv) hwf h1
    rw [hv] at hc
    exact hc
  case call t =>
    refine cov_one rfl ?_ h
    dsimp only [stepOp, Step.call]
    refine covO_bind fun _ _ ↦ covO_bind fun sp hsp ↦ covO_wd (fun _ h1 ↦ ?_) fun _ h2 ↦ covO_some h2
    have hv : (mkSub64 sp (.lit 8)).eval env = m.regs.get64 .rsp - 8#64 := by
      rw [eval_mkSub64, ← hm.regs .rsp sp hsp]
      rfl
    have hc := storeAt_cov (hm.set64 .rsp (v := some (mkSub64 sp (.lit 8))) (x := m.regs.get64 .rsp - 8#64)
      fun _ hu ↦ by cases hu; exact hv) hwf h1
    rw [hv] at hc
    exact hc
  case pop d =>
    cases d with
    | reg _ => exact nil_cov rfl
    | mem a =>
      refine cov_one rfl ?_ h
      dsimp only [stepOp, Step.pop]
      refine covO_bind fun sp hsp ↦ covO_bind fun _ _ ↦ covO_wd (fun _ h1 ↦ ?_) fun _ h2 ↦ covO_some h2
      have hv : (mkAdd64 sp (.lit w.bytes)).eval env = m.regs.get64 .rsp + BitVec.ofNat 64 w.bytes := by
        rw [eval_mkAdd64, ← hm.regs .rsp sp hsp]
        rfl
      exact writeDst_cov (m := { m with regs := m.regs.set64 .rsp (m.regs.get64 .rsp + BitVec.ofNat 64 w.bytes) })
        ⟨_, hm.set64 .rsp (v := some (mkAdd64 sp (.lit w.bytes)))
          (x := m.regs.get64 .rsp + BitVec.ofNat 64 w.bytes) fun _ hu ↦ by cases hu; exact hv, rfl⟩ hwf h1 q
  all_goals first
    | exact nil_cov rfl
    | (simp [stepOp] at h)

/-- A vector operation's case: no memory destination, or a store `cov_tac` closes. -/
syntax "avx_dst " ident term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| avx_dst $d $hm $hwf $q $h) => `(tactic| (cases $d:ident <;> first
    | exact nil_cov rfl
    | exact cov_one rfl (by
        dsimp only [stepAvx, Step.vmov, Step.vmovA, Step.vbin, Step.vun, Step.vunN, Step.vbroadcast128,
          Step.vextract, Step.vinsert, Step.vblendv, Step.vmovOut, Step.vpextrq]
        cov_tac $hm $hwf $q) $h))

/-- **A vector instruction's named stores are covered.** -/
theorem stepAvx_cov {w : AvxWidth} (op : AvxOperation w) (hm : Match env S m) (hwf : env.WF) {x : Exit}
    (h : stepAvx op S = some (S', x)) (q : Std.Rco Int64) :
    ∀ r ∈ instrStores (.avx .W64 w op) m.regs m.df q, Covers env S' r.1 r.2 := by
  cases op
  case vmovdqu d _ => avx_dst d hm hwf q h
  case vmovups d _ => avx_dst d hm hwf q h
  case vmovdqa d _ => avx_dst d hm hwf q h
  case vmovaps d _ => avx_dst d hm hwf q h
  case vpand d _ _ => avx_dst d hm hwf q h
  case vpandn d _ _ => avx_dst d hm hwf q h
  case vpor d _ _ => avx_dst d hm hwf q h
  case vpxor d _ _ => avx_dst d hm hwf q h
  case vxorps d _ _ => avx_dst d hm hwf q h
  case vpunpcklbw d _ _ => avx_dst d hm hwf q h
  case vpunpckhbw d _ _ => avx_dst d hm hwf q h
  case vpunpcklwd d _ _ => avx_dst d hm hwf q h
  case vpunpckhwd d _ _ => avx_dst d hm hwf q h
  case vpunpckldq d _ _ => avx_dst d hm hwf q h
  case vpunpckhdq d _ _ => avx_dst d hm hwf q h
  case vpunpcklqdq d _ _ => avx_dst d hm hwf q h
  case vpunpckhqdq d _ _ => avx_dst d hm hwf q h
  case vmovlhps d _ _ => avx_dst d hm hwf q h
  case vpaddq d _ _ => avx_dst d hm hwf q h
  case vpshufb d _ _ => avx_dst d hm hwf q h
  case vperm2i128 d _ _ _ => avx_dst d hm hwf q h
  case vpclmulqdq d _ _ _ => avx_dst d hm hwf q h
  case vgf2p8affineqb d _ _ _ => avx_dst d hm hwf q h
  case vpblendw d _ _ _ => avx_dst d hm hwf q h
  case vpsllq d _ _ => avx_dst d hm hwf q h
  case vpsrlq d _ _ => avx_dst d hm hwf q h
  case vpslldq d _ _ => avx_dst d hm hwf q h
  case vpshufd d _ _ => avx_dst d hm hwf q h
  case vpermq d _ _ => avx_dst d hm hwf q h
  case vpermd d _ _ => avx_dst d hm hwf q h
  case vpblendvb d _ _ _ => avx_dst d hm hwf q h
  case vpbroadcast _ d _ => avx_dst d hm hwf q h
  case vbroadcastsd d _ => avx_dst d hm hwf q h
  case vbroadcasti128 d _ => avx_dst d hm hwf q h
  case vbroadcastf128 d _ => avx_dst d hm hwf q h
  case vpmovx _ _ d _ => avx_dst d hm hwf q h
  case vextracti128 d _ _ => avx_dst d hm hwf q h
  case vinserti128 d _ _ _ => avx_dst d hm hwf q h
  case vinsertf128 d _ _ _ => avx_dst d hm hwf q h
  case vmovOut _ d _ => avx_dst d hm hwf q h
  case vpextrq d _ _ => avx_dst d hm hwf q h
  all_goals first
    | exact nil_cov rfl
    | (simp [stepAvx] at h)

/-- **A directive the executor steps: its named stores are covered** by the state after it. -/
theorem stepD_cov {i : Instr} (hm : Match env S m) (hwf : env.WF) {x : Exit}
    (h : stepD (.instr i) S = some (S', x)) (q : Std.Rco Int64) :
    ∀ r ∈ instrStores i m.regs m.df q, Covers env S' r.1 r.2 := by
  cases i with
  | regular asz w op =>
    cases asz
    case W64 => exact stepOp_cov op hm hwf h q
    all_goals simp [stepD] at h
  | avx asz w op =>
    cases asz
    case W64 => exact stepAvx_cov op hm hwf h q
    all_goals simp [stepD] at h

end

end X86.Sym
