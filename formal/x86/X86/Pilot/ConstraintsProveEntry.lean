module

public import X86.Pilot.ConstraintsProveInit
public import X86.Pilot.ConstraintsProveWalksZ
import all X86.Pilot.ConstraintsProveWalksA
import all X86.Pilot.ConstraintsProveWalksZ
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the entry (`EntryOk`)

Walk `w0` (the pushes at `SA`, RBP, the frame aligned) to 10 (`prologue`: `Body`, the arguments in their registers),
then `w10` (two airs or more to 36, one to 44) or, without airs, `w10z` to 71 with the dangling tables `8` (`w10z`
has no region at the airs, which need not be mapped; its other leaf is stuck behind the test of RDX).
-/

namespace X86.Pilot.ConstraintsProveEntry

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveInit X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksA X86.Pilot.ConstraintsProveWalksZ
open X86.Pilot.StackOpenDefs (at' PsBytes)
open X86.Pilot.ConstraintsProvePs (psBytes_congr)

@[expose] public section

/-- The airs' count less one, as the binary computes it (`88 (n - 1) / 8` times `11⁻¹`). -/
theorem cnt_eval {n : Nat} (h2 : 2 ≤ n) (h32 : n < 2 ^ 32) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 3353953467947191203) (BinOp.apply .shr .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 18446744073709551528) (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 88)))
      (BitVec.ofNat 64 3)) = BitVec.ofNat 64 (n - 1) := by
  have e2 : (BitVec.ushiftRight (BitVec.ofNat 64 18446744073709551528 + BitVec.ofNat 64 n * BitVec.ofNat 64 88)
      3).toNat = 11 * (n - 1) := by
    change ((BitVec.ofNat 64 18446744073709551528 + BitVec.ofNat 64 n * BitVec.ofNat 64 88) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]
    omega
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, e2]
  simp only [BitVec.toNat_ofNat, Width.bits]
  rw [← Nat.mul_assoc, Nat.mul_mod, show 3353953467947191203 * 11 % 2 ^ 64 = 1 from rfl, Nat.one_mul, Nat.mod_mod]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- No owned block. -/
theorem heap_nil (hpre : Pre K Kc D m) (d : DataMem) : Heap K m d [] :=
  ⟨by rw [List.nil_append]; exact hpre.wSep, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- **What every cut keeps, from the entry through writes among the saves.** -/
theorem body_stk (hpre : Pre K Kc D m) {d' : MachineData} {pc : Int64} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d'.dmem X) (hX : ∀ q, X q → InRange (SA m) 48 q) (hk : Kept m.dmem d'.dmem)
    (hdf : d'.df = m.df) (hsp : rspOf d' = G m) (hbp : reg d' .rbp = SA m + 40#64)
    (hsv : WordsAt d'.dmem (SA m) (svWs m)) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  obtain ⟨pA, pN⟩ := ps_stack hpre
  have wG := hpre.stk.wG
  have wN := hpre.stk.wNw
  have bN := AllocModel.base_nw
  unfold Apart at wG pA
  unfold NoWrap at wN pN bN
  have hS : ∀ q, X q → (SA m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat + 48 := fun q hq => by
    have := hX q hq
    rw [inRange_iff (by omega)] at this
    exact this
  have hlv : ∀ q, live d'.dmem q = live m.dmem q := live_eq hf fun i hi hx => by
    have := hS _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hpw : ∀ o, o + 8 ≤ 280 → word d'.dmem (psP m + BitVec.ofNat 64 o) =
      word m.dmem (psP m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi hx => by
    have := hS _ hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hv : ∀ o e, o + 24 ≤ 280 → VecAt m.dmem (at' (psP m) o) e → VecAt d'.dmem (at' (psP m) o) e :=
    fun o _ ho h => h.keep (hpw o (by omega))
      (by unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 8) (by omega))
      (by unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hpw (o + 16) (by omega)]) hlv hk
  have hnS : ∀ q, PsBytes m.dmem (psP m) q → ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) :=
    fun q hq hin => (hpre.psR q hq).2.1 (by
      show InRange (W K m) (stack + K + 8) q
      rw [inRange_iff (by omega)]
      omega)
  have hps : ∀ q, PsBytes m.dmem (psP m) q → d'.dmem.get? q = m.dmem.get? q :=
    fun q hq => hf q fun hx => hnS q hq (by have := hS q hx; omega)
  refine ⟨hsp, hbp, hsv, hdf, hf.mono fun q hx => .inl ⟨Stack K m, by simp [wrL], ?_⟩, KeptOut.of_kept hk _,
    fun q _ _ => hlv q, ⟨hv 232 16 (by decide) hpre.psOk.stream, hv 256 24 (by decide) hpre.psOk.merkle⟩,
    fun q hq h' => hnS q ((psBytes_congr hps q).mp hq) (by omega), fun q hq => by
      have hq' := (psBytes_congr hps q).mp hq
      exact ⟨by rw [hps q hq']; exact (hpre.psR q hq').1, (hpre.psR q hq').2.2.1⟩,
    fun q hq => (hpre.psR q ((psBytes_congr hps q).mp hq)).2.2.2,
    (ps_facts hps hpre.ground hpre.n4 (fun _ h => .inr h) hpre.sm hpre.mkO).1,
    (ps_facts hps hpre.ground hpre.n4 (fun _ h => .inr h) hpre.sm hpre.mkO).2.1,
    (ps_facts hps hpre.ground hpre.n4 (fun _ h => .inr h) hpre.sm hpre.mkO).2.2.1,
    (ps_facts hps hpre.ground hpre.n4 (fun _ h => .inr h) hpre.sm hpre.mkO).2.2.2.1,
    (ps_facts hps hpre.ground hpre.n4 (fun _ h => .inr h) hpre.sm hpre.mkO).2.2.2.2⟩
  show InRange (W K m) (stack + K + 8) q
  have := hS q hx
  rw [inRange_iff (by omega)]
  omega

omit [XHost] [AllocModel] in
/-- The body's RSP, as `w0` computes it. -/
theorem g_eval (m : MachineData) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m + BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 800) = G m := by
  simp only [BinOp.apply, low_W64, ext_W64, add_ofNat_zero]
  rfl

/-- **The prologue** (0 to 10, `w0`): the pushes, RBP, the frame aligned; the arguments' registers and the transcript
kept. -/
theorem prologue {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) :
    Eventually stepX (fun st => st.pc = Host.addrOf (k + 10) ∧ Body K m st ∧
      (∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], st.data.regs.get64 q = m.regs.get64 q) ∧
      psAt m st.data.dmem = s0 m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have wN := hpre.stk.wNw
  unfold NoWrap at wN
  obtain ⟨sM, sN⟩ := part_ok (b := SA m) (n := 56) hpre.stk.wMap hpre.stk.wNw (Kept.refl m.dmem) (by omega)
    (by omega)
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨sM, sN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (BitVec.sub_add_cancel (rspOf m) _)).symm, trivial⟩
      trivial trivial trivial
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  ok_split w0_ok with kp bp sp l0 l8 l16 l24 l32 l40 ww rg
  have hk1 : Kept m.dmem d1.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem d1.dmem (InRange (SA m + BitVec.ofNat 64 0) (48 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (sN.mono (by decide)) (by decide)
  rw [add_ofNat_zero] at hf1
  have hw1 : ∀ o, o + 8 ≤ 56 → word d1.dmem (SA m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [rg]; rfl) rfl ho
  have hkp : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      d1.regs.get64 q = m.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hsv : WordsAt d1.dmem (SA m) (svWs m) := by
    intro p hp
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw1 0 (by decide), l0]; rfl
    · rw [hw1 8 (by decide), l8]; rfl
    · rw [hw1 16 (by decide), l16]; rfl
    · rw [hw1 24 (by decide), l24]; rfl
    · rw [hw1 32 (by decide), l32]; rfl
    · rw [hw1 40 (by decide), l40]; rfl
    · show word d1.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      have e48 : (SA m + BitVec.ofNat 64 48).toNat = (SA m).toNat + 48 := toNat_add_ofNat _ _ (by omega)
      rw [keepW hf1 (by omega) fun q hq => by rw [inRange_iff (by omega)] at hq; omega]
      exact congrArg (word m.dmem) (BitVec.sub_add_cancel (rspOf m) _)
  have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans (g_eval m)
  have hbp : reg d1 .rbp = SA m + 40#64 := (hm1.regs .rbp _ bp).trans (eval_ptr rfl 40)
  refine .done _ ⟨hpc1, body_stk hpre hf1 (fun _ h => h) hk1 hm1.df hsp hbp hsv, fun q hq => hkp q ?_,
    X86.Pilot.StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => (hpre.psR q hq).2.1 ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)] at hx ⊢
    omega

end

end

end X86.Pilot.ConstraintsProveEntry
