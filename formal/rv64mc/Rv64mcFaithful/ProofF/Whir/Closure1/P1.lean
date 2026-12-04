/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P1

  **Part B1 of `verify_stacked_opening`'s closure 1** (labels 0 to 46, 148, 194, 195): from the entry's cut C0, the
  prologue (the thirteen saves, `n`, `16 n` at `0x20`); with no claim, `wp = 8` and CT at label 149; else the weights'
  buffer from `allocate_first_fit(ALLOC + 8, 8, 16 n)` (its result at `sp + 0x40`), its failure to `halt` (the stop's
  `¬ Room`, by `stop_buf` and `Lemmas.room_of_buf`), `used += size`, the loop's slots, and CL at claim 0 (label 59).
  Three executor runs: `s0` (label 0), `s1` (labels 1 to 20, 148), `s2` (labels 21 to 46, 194, 195).

  ## Main results

  * `B1.kp_of`: the inputs kept (`Kp`) by the entry's write set; `B1.claims_keep` for the claims.
  * `B1.fr_keep`, `B1.pro_fr`: the frame after the prologue and through later steps.
  * `B1.ct0_of`: CT with no claim; `B1.cl_of`: CL at claim 0 after the allocation returned.
  * `b1_proof`: `B1Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Lemmas
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)

namespace B1

/-! ## Words and frame slots -/

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem sm_off {M : MachineState} {t v : Word} {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (h : c ≠ d) :
    (M.setMem (t + BitVec.ofNat 64 d) v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => ofNat_ne hc hd h ((BitVec.add_right_inj t).1 he)

theorem fws {P : Word → Prop} {M M' : MachineState} {q v : Word} (h : FrameW P M M') (hq : P q) :
    FrameW P M (M'.setMem q v) := fun a ha => by
  rw [MachineState.getMem_setMem_ne fun e => ha (by subst e; exact hq)]
  exact h a ha

theorem ne_tn {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg BitVec.toNat e)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- The entry's stack pointer: room for the frame above the stack limit, below the windows' top. -/
theorem lohi {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} (hH : Hyp env p i L n need X Q ret top) :
    X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat ∧ (X.regs .x2).toNat ≤ 0xc0000000 := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have := F.room
  subst hXe
  rw [hx2]
  omega

theorem sp_toNat {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat) :
    X.sp.toNat = (X.regs .x2).toNat - 0xc0 := toNat_neg (k := 0xc0) rfl (by omega)

theorem at_toNat {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o < 0xc0) :
    (X.sp + BitVec.ofNat 64 o).toNat = (X.regs .x2).toNat - 0xc0 + o := by
  rw [toNat_add_ofNat (by rw [sp_toNat hlo]; omega), sp_toNat hlo]

/-- The words of the entry's stack below its top. -/
def StkW (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat

theorem at_stk {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {o : Nat} (ho : o + 8 ≤ 0xc0) : StkW X (X.sp + BitVec.ofNat 64 o) := by
  have e := at_toNat hlo hhi (o := o) (by omega)
  unfold StkW
  omega

theorem stk_step {X : Ctx} {lv : List Hole} {a : Word} (h : StkW X a) : StepW X.env lv (X.regs .x2) a :=
  StepW.stack h.1 h.2

/-- A word apart from the frame is no frame slot. -/
theorem nslot {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {a : Word}
    (h : a.toNat < (X.regs .x2).toNat - 0xc0 ∨ (X.regs .x2).toNat ≤ a.toNat) {o : Nat} (ho : o < 0xc0) :
    a ≠ X.sp + BitVec.ofNat 64 o :=
  ne_tn (by rw [at_toNat hlo hhi ho]; omega)

/-! ## The environment's words -/

/-- **The environment's 24 bytes**: 8-aligned, in a window, below the stack limit or at or above the entry's top. -/
theorem env_w {X : Ctx} (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) :
    (X.regs .x10).toNat % 8 = 0 ∧
      ((0x10000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 24 ≤ 0x78000000) ∨
        (0xa0000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 24 ≤ 0xc0000000)) ∧
      ((X.regs .x10).toNat + 24 ≤ X.env.stackLimit.toNat ∨ (X.regs .x2).toNat ≤ (X.regs .x10).toNat) := by
  obtain ⟨ha, hR, -⟩ := hP
  unfold ReadOk at hR
  rcases hR with h | ⟨hw, hs⟩
  · omega
  rw [inWindow_iff] at hw
  have e : (BitVec.ofNat 64 ((X.regs .x10).toNat / 8 * 8)).toNat = (X.regs .x10).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (X.regs .x10).isLt; omega)]; omega
  rw [e] at hw
  refine ⟨ha, ?_, ?_⟩ <;> omega

/-- The claims' count is small: their slice ends below `2^64`. -/
theorem len_lt {X : Ctx}
    (h : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)) :
    80 * X.cs.length < 2 ^ 64 := by
  rcases h with h | ⟨⟨h, -⟩, -⟩
  · simp [h]
  · simp only [GenF.Layouts.StackClaim.byteSize] at h; omega

theorem shl4 {k : Nat} (hk : 80 * k < 2 ^ 64) : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The prologue's memory -/

/-- **The thirteen saves** (labels 1 to 13). -/
def sv (X : Ctx) : MachineState :=
  ((((((((((((X.m.setMem (X.sp + 184#64) (X.regs Reg.x1)).setMem (X.sp + 176#64) (X.regs Reg.x8)).setMem
    (X.sp + 168#64) (X.regs Reg.x9)).setMem (X.sp + 160#64) (X.regs Reg.x18)).setMem
    (X.sp + 152#64) (X.regs Reg.x19)).setMem (X.sp + 144#64) (X.regs Reg.x20)).setMem
    (X.sp + 136#64) (X.regs Reg.x21)).setMem (X.sp + 128#64) (X.regs Reg.x22)).setMem
    (X.sp + 120#64) (X.regs Reg.x23)).setMem (X.sp + 112#64) (X.regs Reg.x24)).setMem
    (X.sp + 104#64) (X.regs Reg.x25)).setMem (X.sp + 96#64) (X.regs Reg.x26)).setMem
    (X.sp + 88#64) (X.regs Reg.x27)

/-- **The prologue's memory** (labels 1 to 19): the saves, `16 n` at `0x20`. -/
def proM (X : Ctx) : MachineState :=
  (sv X).setMem (X.sp + 32#64) (BitVec.ofNat 64 (16 * X.cs.length))

/-- A word apart from the frame reads through the saves. -/
theorem sv_get {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {a : Word}
    (h : a.toNat < (X.regs .x2).toNat - 0xc0 ∨ (X.regs .x2).toNat ≤ a.toNat) : (sv X).getMem a = X.m.getMem a := by
  unfold sv
  simp (disch := exact nslot hlo hhi h (by omega)) only [MachineState.getMem_setMem_ne]

/-! ## The inputs kept -/

/-- A word of a region the entry keeps (`KeptH` at the entry's blocks) is kept by the entry's write set. -/
theorem kw {X : Ctx} {M : MachineState} {a : Word} {k : Nat} (hK : KeptH X.env X.live [] (X.regs .x2) a k)
    (hf : FrameW X.Wr X.m M) {x : Word} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + k) :
    M.getMem x = X.m.getMem x :=
  hf x (hK x h1 h2)

theorem elist_keep {X : Ctx} {M : MachineState} {a : Word} {es : List (Word × Word)}
    (hK : KeptH X.env X.live [] (X.regs .x2) a (GenF.Layouts.E.byteSize * es.length)) (hf : FrameW X.Wr X.m M)
    (h : EListAtH X.m a es) : EListAtH M a es := by
  obtain ⟨hlt, he⟩ := h
  refine ⟨hlt, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := he k hk
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at e0 e1 hK hlt ⊢
  have t : ∀ c, c < 16 → (a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c).toNat = a.toNat + 16 * k + c :=
    fun c hc => by rw [toNat_add_ofNat, toNat_add_ofNat] <;> (try rw [toNat_add_ofNat]) <;> omega
  exact ⟨(kw hK hf (by rw [t 0 (by omega)]; omega) (by rw [t 0 (by omega)]; omega)).trans e0,
    (kw hK hf (by rw [t 8 (by omega)]; omega) (by rw [t 8 (by omega)]; omega)).trans e1⟩

/-- **The claims kept** by the entry's write set: their slice is kept, their blocks are in use. -/
theorem claims_keep {X : Ctx} {M : MachineState}
    (hK : X.cs = [] ∨ KeptH X.env X.live [] (X.regs .x2) X.cp (GenF.Layouts.StackClaim.byteSize * X.cs.length))
    (hcl : StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)
    (hf : FrameW X.Wr X.m M) : StackClaimsSliceH M X.cp X.cs X.cb := by
  obtain ⟨⟨hlt, ebs, hlen, hcbe, hel⟩, hcb⟩ := hcl
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have nb : ∀ b ∈ ebs.flatten, ∀ x : Word, b.Mem x.toNat → M.getMem x = X.m.getMem x := fun b hb x hm => by
    obtain ⟨hbl, i1, i2, -⟩ := hcb b (hcbe ▸ hb)
    simp only [Hole.Mem, Hole.stop] at hm
    refine hf x fun hw => ?_
    unfold Ctx.Wr HeapW MayWriteH at hw
    rcases hw with h | h | h | ⟨-, -, h⟩
    · omega
    · exact h
    · omega
    · exact h ⟨b, hbl, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine ⟨hlt, ebs, hlen, hcbe, fun k h h' => ?_⟩
  have hK' := hK.resolve_left (List.ne_nil_of_length_pos (by omega))
  obtain ⟨hw, ⟨e0, e1⟩⟩ := hel k h h'
  simp only [GenF.Layouts.StackClaim.byteSize, GenF.Layouts.StackClaim.f0, GenF.Layouts.StackClaim.f1,
    GenF.Layouts.E.c0, GenF.Layouts.E.c1, EAtH] at hw e0 e1 hlt hK' ⊢
  have ad : ∀ o c, o ≤ 80 → c ≤ 80 - o →
      (X.cp + BitVec.ofNat 64 (80 * k + o) + BitVec.ofNat 64 c).toNat = X.cp.toNat + 80 * k + o + c :=
    fun o c ho hc => by rw [toNat_add_ofNat, toNat_add_ofNat] <;> (try rw [toNat_add_ofNat]) <;> omega
  refine ⟨Multilinear.ExtendClaims.stackWeight_move hw (fun o ho _ => ?_) fun y ⟨b, hb, hm⟩ => nb b ?_ y hm,
    ?_, ?_⟩
  · exact kw hK' hf (by rw [ad 0 o (by omega) (by omega)]; omega) (by rw [ad 0 o (by omega) (by omega)]; omega)
  · exact List.mem_flatten.2 ⟨_, List.getElem_mem h', hb⟩
  · exact (kw hK' hf (by rw [ad 64 0 (by omega) (by omega)]; omega)
      (by rw [ad 64 0 (by omega) (by omega)]; omega)).trans e0
  · exact (kw hK' hf (by rw [ad 64 8 (by omega) (by omega)]; omega)
      (by rw [ad 64 8 (by omega) (by omega)]; omega)).trans e1

/-- **24 readable bytes** at an 8-aligned address: in a window, below the stack limit or at or above `sp`. -/
theorem rd24 {env : EnvH} {sp a : Word} (ha : a.toNat % 8 = 0) (hR : ReadOk env sp a 24) :
    ((0x10000000 ≤ a.toNat ∧ a.toNat + 24 ≤ 0x78000000) ∨
        (0xa0000000 ≤ a.toNat ∧ a.toNat + 24 ≤ 0xc0000000)) ∧
      (a.toNat + 24 ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) := by
  unfold ReadOk at hR
  rcases hR with h | ⟨hw, hs⟩
  · omega
  rw [inWindow_iff] at hw
  have e : (BitVec.ofNat 64 (a.toNat / 8 * 8)).toNat = a.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; omega)]; omega
  rw [e] at hw
  refine ⟨?_, ?_⟩ <;> omega

/-- **The inputs kept** by the entry's write set (`Kp`). -/
theorem kp_of {X : Ctx} {M : MachineState} (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m)
    (hcl : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b))
    (hf : FrameW X.Wr X.m M) : Kp X M := by
  obtain ⟨e8, hR, hK, hn, hC, s8, hRs, hKs, hSs, hKss, hSp, hKp, -⟩ := hP
  have w := (rd24 e8 hR).1
  have ws := (rd24 s8 hRs).1
  have t : ∀ c, c < 24 → (X.regs .x10 + BitVec.ofNat 64 c).toNat = (X.regs .x10).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have ts : ∀ c, c < 24 → (X.sh + BitVec.ofNat 64 c).toNat = X.sh.toNat + c := fun c hc =>
    toNat_add_ofNat (by unfold Ctx.sh; omega)
  refine ⟨kw hK hf le_rfl (by omega), (kw hK hf (by rw [t 8 (by omega)]; omega)
    (by rw [t 8 (by omega)]; omega)).trans hn, kw hK hf (by rw [t 16 (by omega)]; omega)
    (by rw [t 16 (by omega)]; omega), ?_,
    kw hKs hf (by rw [ts 8 (by omega)]; unfold Ctx.sh; omega) (by rw [ts 8 (by omega)]; unfold Ctx.sh; omega),
    kw hKs hf (by rw [ts 16 (by omega)]; unfold Ctx.sh; omega) (by rw [ts 16 (by omega)]; unfold Ctx.sh; omega),
    elist_keep (by rw [List.length_map]; exact hKss) hf hSs.2.1,
    elist_keep (by rw [List.length_map]; exact hKp) hf hSp.2.1⟩
  rcases hcl with h | h
  · exact .inl h
  · exact .inr ⟨claims_keep (hC.imp id fun h => h.2.2.1) h hf, h.2⟩

/-! ## The frame -/

/-- The saved registers' slots. -/
def frSlots : List Nat := [0x58, 0x60, 0x68, 0x70, 0x78, 0x80, 0x88, 0x90, 0x98, 0xa0, 0xa8, 0xb0, 0xb8]

theorem pro_stk {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) : FrameW (StkW X) X.m (proM X) := by
  unfold proM sv
  repeat refine fws ?_ (at_stk hlo hhi (by omega))
  exact FrameW.refl _ _

theorem pro_wr {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) : FrameW (StepW X.env X.live (X.regs .x2)) X.m (proM X) :=
  (pro_stk hlo hhi).mono fun _ ha => stk_step ha

/-- **The frame after the prologue.** -/
theorem pro_fr {X : Ctx} {r : Reg → Word} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hS : X.env.Static X.m) (h2 : r .x2 = X.sp) : Fr X r (proM X) := by
  have hk := pro_stk hlo hhi
  have hl := X.env.layout
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 13
  · exact pro_wr hlo hhi
  · exact X.env.static_frameW hS hk fun a ha => .inr (by unfold StkW at ha; omega)
  · unfold proM sv; simp only [MachineState.code_setMem]
  all_goals unfold proM sv Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]

/-- **The frame kept** by a change inside a step's write set at the entry's top, the saved registers' slots alone. -/
theorem fr_keep {X : Ctx} {r r' : Reg → Word} {M M' : MachineState} (hF : Fr X r M)
    (hk : FrameW (StepW X.env X.live (X.regs .x2)) M M')
    (hsl : ∀ o ∈ frSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    Fr X r' M' := by
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have sl : ∀ o, o ∈ frSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩ := hF
  refine ⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, hFW.trans hk fun _ ha => ha, X.env.static_frameW hS hk fun a ha => ?_,
    hc.trans hC⟩
  unfold StepW MayWriteH at ha
  rcases ha with h | h | h | ⟨h1, h2, -⟩
  · omega
  · exact h.elim
  · omega
  · omega

/-! ## The weights' buffer -/

/-- **The memory before the allocation** (labels 22, 23): `n` at `0x28`, the environment's address at `0x18`. -/
def preM (X : Ctx) : MachineState :=
  ((proM X).setMem (X.sp + 40#64) (BitVec.ofNat 64 X.cs.length)).setMem (X.sp + 24#64) (X.regs .x10)

/-- **The memory at the loop's head** (labels 37 to 45) after the allocator's call `m1`: the niche's start, `wp`
and the allocator static stored, `used += size`, the point's pointer at `0x30`. -/
def m2 (X : Ctx) (m1 : MachineState) : MachineState :=
  ((((m1.setMem (X.sp + 56#64) 9223372036854775808#64).setMem (X.sp + 8#64) (m1.getMem (X.sp + 64#64))).setMem
    (X.sp + 16#64) (BitVec.ofNat 64 X.env.alloc.heap)).setMem (BitVec.ofNat 64 X.env.alloc.heap)
    (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 80#64))).setMem (X.sp + 48#64) (X.regs .x11)

/-- **What the allocator's call kept of the frame**: every slot but the result's three words. -/
theorem m1_get {X : Ctx} {m1 Mp : MachineState} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 64#64 ∨ a = X.sp + 64#64 + 8 ∨
      a = X.sp + 64#64 + 16) → m1.getMem a = Mp.getMem a)
    {o : Nat} (ho : o + 8 ≤ 0xc0) (h64 : o ≠ 64) (h72 : o ≠ 72) (h80 : o ≠ 80) :
    m1.getMem (X.sp + BitVec.ofNat 64 o) = Mp.getMem (X.sp + BitVec.ofNat 64 o) := by
  have hsp := sp_toNat hlo
  have eo := at_toNat hlo hhi (o := o) (by omega)
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  refine h _ fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · unfold StepW MayWriteH at hw
    rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega
  · have := congrArg BitVec.toNat hw; rw [eo, at_toNat hlo hhi (o := 64) (by omega)] at this; omega
  · rw [BitVec.add_assoc, show (64#64 + 8 : Word) = BitVec.ofNat 64 72 by decide] at hw
    have := congrArg BitVec.toNat hw; rw [eo, at_toNat hlo hhi (o := 72) (by omega)] at this; omega
  · rw [BitVec.add_assoc, show (64#64 + 16 : Word) = BitVec.ofNat 64 80 by decide] at hw
    have := congrArg BitVec.toNat hw; rw [eo, at_toNat hlo hhi (o := 80) (by omega)] at this; omega

/-- A word apart from the frame reads through the prologue's and the arguments' stores. -/
theorem pre_get {X : Ctx} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) {a : Word}
    (h : a.toNat < (X.regs .x2).toNat - 0xc0 ∨ (X.regs .x2).toNat ≤ a.toNat) :
    (preM X).getMem a = X.m.getMem a := by
  unfold preM proM
  rw [MachineState.getMem_setMem_ne (nslot hlo hhi h (by omega)), MachineState.getMem_setMem_ne
    (nslot hlo hhi h (by omega)), MachineState.getMem_setMem_ne (nslot hlo hhi h (by omega)), sv_get hlo hhi h]

/-- **The weights' buffer's failure** at the entry: no room for its size. -/
theorem stop_buf {X : Ctx} {g : LHeap} (hg : GhostOk X.env.alloc g X.live) (hhi : g.list.hi ≤ X.τ)
    (h0 : 0 < X.cs.length) (hn : galloc g (16 * X.cs.length) 8 = none) :
    ¬ Room X.env.alloc X.τ (wδ X.cs.length) := by
  intro hR
  refine galloc_none_not_room hg hhi ⟨1, rfl⟩ hn ?_
  unfold wδ allocP at hR
  simp only [GenF.Layouts.E.byteSize, show 16 * X.cs.length ≠ 0 by omega, ↓reduceIte] at hR
  exact hR

/-- **CT with no claim** (label 149 from 148): `wp = 8`, no block, the prologue's memory. -/
theorem ct0_of {X : Ctx} {r : Reg → Word} {g : LHeap} (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m)
    (hcl : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b))
    (hS0 : X.env.Static X.m) (hAt : AllocAt X.env.alloc X.m g X.live) (hhi0 : g.list.hi ≤ X.τ)
    (h0 : X.cs.length = 0) (r2 : r .x2 = X.sp) (r8 : r .x8 = BitVec.ofNat 64 X.cs.length)
    (r10 : r .x10 = X.regs .x10) (r18 : r .x18 = BitVec.ofNat 64 X.env.alloc.heap) (r19 : r .x19 = 8#64) :
    CTAt X 8#64 [] [] r (proM X) := by
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  refine ⟨pro_fr hlo hhi hS0 r2, kp_of hP hcl (pro_wr hlo hhi), ?_, by rw [h0]; rfl,
    ⟨.inl ⟨by simp [h0], rfl⟩, by simp [h0], ⟨by simp, fun k hk => absurd hk (by simp)⟩⟩, r8, r10, r18, r19,
    ⟨g, X.live, allocAt_keep hAt (pro_stk hlo hhi) fun a ha => ?_, by simp, by simp, ?_⟩⟩
  · unfold proM Ctx.at_; rw [MachineState.getMem_setMem_eq]
  · unfold StkW at ha; omega
  · rw [h0]; simp only [wδ, allocP, Nat.mul_zero, ↓reduceIte, Nat.add_zero]; exact hhi0

/-- **CL at claim 0** (label 59) from the state after the allocator's call `m1` returned `q`. -/
theorem cl_of {X : Ctx} {r' : Reg → Word} {m1 : MachineState} {g g' : LHeap} {q : Nat}
    (hlo : X.env.stackLimit.toNat + 0xc0 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m)
    (hcl : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b))
    (hS0 : X.env.Static X.m) (h0 : 0 < X.cs.length)
    (hF1 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 64#64 ∨ a = X.sp + 64#64 + 8 ∨
      a = X.sp + 64#64 + 16) → m1.getMem a = (preM X).getMem a)
    (hC1 : m1.code = (preM X).code)
    (hN : AffNew X.env g X.live X.τ (16 * X.cs.length) 8 q g' (X.sp + 64#64).toNat
      (BitVec.ofNat 64 X.env.alloc.heap) m1)
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = 1#64) (r9 : r' .x9 = m1.getMem (X.sp + 64#64) + 8#64)
    (r18 : r' .x18 = m1.getMem (X.sp + 40#64)) (r20 : r' .x20 = X.regs .x11) (r21 : r' .x21 = X.regs .x12)
    (r22 : r' .x22 = (preM X).getMem (X.regs .x10)) :
    CLAt X 0 (BitVec.ofNat 64 q) [] [⟨q, alignSize (16 * X.cs.length)⟩] r' (m2 X m1) := by
  have hn := len_lt hcl
  have hsp := sp_toNat hlo
  have e : ∀ k, k < 0xc0 → (X.sp + BitVec.ofNat 64 k).toNat = (X.regs .x2).toNat - 0xc0 + k := fun k hk =>
    at_toNat hlo hhi hk
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hst := X.env.stat_le_stack
  have hl := X.env.layout
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have e64 := e 64 (by omega)
  have hD0 := hN.done (X.sp + 80#64) (by rw [e 80 (by omega), e64])
  have hD := ((hD0.under (s' := X.sp + 56#64) (w := 9223372036854775808#64) (by rw [e 56 (by omega)]; omega)
    (by rw [e 56 (by omega)]; omega)).under (s' := X.sp + 8#64) (w := m1.getMem (X.sp + 64#64))
    (by rw [e 8 (by omega)]; omega) (by rw [e 8 (by omega)]; omega)).under (s' := X.sp + 16#64)
    (w := BitVec.ofNat 64 X.env.alloc.heap) (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega)]; omega)
  have hD2 : AllocNew X.env g X.live X.τ (16 * X.cs.length) 8 q g' (m2 X m1) :=
    hD.keep (W := fun a => a = X.sp + 48#64) (fws (FrameW.refl _ _) rfl) fun a ha => keepA_out hD.mem.1
      ⟨.inr (by rw [ha, e 48 (by omega)]; omega), .inr (by rw [ha, e 48 (by omega)]; omega)⟩
  have hq := hD2.hi
  have hs8 := le_alignSize (16 * X.cs.length)
  have hq64 : q < 2 ^ 64 := by omega
  have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]
  have hQ : m1.getMem (X.sp + 64#64) = BitVec.ofNat 64 q :=
    BitVec.eq_of_toNat_eq (by rw [hN.ptr _ rfl, hqn])
  have nA : ∀ o, o < 0xc0 → X.sp + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 X.env.alloc.heap := fun o ho h => by
    have := congrArg BitVec.toNat h; rw [e o ho, hA8] at this; omega
  have hAk : ∀ o v (M' : MachineState), o < 0xc0 →
      (M'.setMem (BitVec.ofNat 64 X.env.alloc.heap) v).getMem (X.sp + BitVec.ofNat 64 o) =
        M'.getMem (X.sp + BitVec.ofNat 64 o) := fun o _ _ ho => MachineState.getMem_setMem_ne (nA o ho)
  have m1g : ∀ o, o + 8 ≤ 0xc0 → o ≠ 64 → o ≠ 72 → o ≠ 80 →
      m1.getMem (X.sp + BitVec.ofNat 64 o) = (preM X).getMem (X.sp + BitVec.ofNat 64 o) :=
    fun o ho a b c => m1_get hlo hhi hF1 ho a b c
  have hstk : ∀ o, o + 8 ≤ 0xc0 → StepW X.env X.live (X.regs .x2) (X.sp + BitVec.ofNat 64 o) := fun o ho =>
    stk_step (at_stk hlo hhi ho)
  have hk : FrameW (StepW X.env X.live (X.regs .x2)) (proM X) (m2 X m1) := by
    have k1 : FrameW (StepW X.env X.live (X.regs .x2)) (proM X) (preM X) :=
      fws (fws (FrameW.refl _ _) (hstk 40 (by omega))) (hstk 24 (by omega))
    refine (k1.trans (fun a ha => hF1 a ha) fun a h => ?_).trans ?_ fun _ h => h
    · rcases h with h | rfl | rfl | rfl
      · exact h.mono (fun b hb => hb) (by omega)
      · exact hstk 64 (by omega)
      · rw [BitVec.add_assoc]; exact hstk 72 (by omega)
      · rw [BitVec.add_assoc]; exact hstk 80 (by omega)
    · unfold m2
      exact fws (fws (fws (fws (fws (FrameW.refl _ _) (hstk 56 (by omega))) (hstk 8 (by omega)))
        (hstk 16 (by omega))) (StepW.static (by omega) (by omega))) (hstk 48 (by omega))
  have hcode : (m2 X m1).code = (proM X).code := by
    unfold m2; simp only [MachineState.code_setMem]; rw [hC1]; unfold preM; simp only [MachineState.code_setMem]
  have hsl : ∀ o, o + 8 ≤ 0xc0 → o ≠ 56 → o ≠ 8 → o ≠ 16 → o ≠ 48 → o ≠ 64 → o ≠ 72 → o ≠ 80 →
      o ≠ 40 → o ≠ 24 → (m2 X m1).getMem (X.at_ o) = (proM X).getMem (X.at_ o) := by
    intro o ho a1 a2 a3 a4 a5 a6 a7 a8 a9
    unfold m2 Ctx.at_
    rw [sm_off (by omega) (by omega) a4, hAk o _ _ (by omega), sm_off (by omega) (by omega) a3,
      sm_off (by omega) (by omega) a2, sm_off (by omega) (by omega) a1, m1g o ho a5 a6 a7]
    unfold preM
    rw [sm_off (by omega) (by omega) a9, sm_off (by omega) (by omega) a8]
  refine ⟨fr_keep (pro_fr hlo hhi hS0 r2) hk (fun o ho => by
      simp only [frSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
      exact hsl o (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) r2 hcode,
    kp_of hP hcl ((pro_wr hlo hhi).trans hk fun _ h => h), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h0, rfl,
    ⟨.inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, _, rfl, hqn.symm, rfl⟩,
      by rw [hqn]; simp only [GenF.Layouts.E.byteSize]; omega, ⟨by simp; omega, fun k hk => absurd hk (by simp)⟩⟩,
    r8, ?_, ?_, r20, r21, ?_, ⟨g', _, hD2.mem, List.Perm.refl _, fun b hb => ?_, ?_⟩⟩
  rotate_left 7
  · rw [r9, hQ]; rfl
  · rw [r18, m1g 40 (by omega) (by omega) (by omega) (by omega)]; unfold preM
    rw [sm_off (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq, Nat.sub_zero]
  · obtain ⟨-, -, hx⟩ := env_w hP
    rw [r22, pre_get hlo hhi (by omega)]
    simp [Ctx.cp]
  · rw [List.mem_singleton.1 hb]; exact hD2.fresh
  · unfold wδ allocP
    simp only [GenF.Layouts.E.byteSize, show 16 * X.cs.length ≠ 0 by omega, ↓reduceIte]
    exact hD2.top
  all_goals simp (disch := omega) only [m2, preM, proM, Ctx.at_, sm_off, hAk, m1g, MachineState.getMem_setMem_eq,
    hQ, GenF.Layouts.E.byteSize]

/-! ## The runs -/

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- The registers at label 21 (`n > 0`). -/
def R42 (X : Ctx) (r : Reg → Word) : Prop :=
  0 < X.cs.length ∧ r .x2 = X.sp ∧ r .x8 = BitVec.ofNat 64 X.cs.length ∧ r .x10 = X.regs .x10 ∧
    r .x12 = X.regs .x12 ∧ r .x13 = BitVec.ofNat 64 (16 * X.cs.length) ∧
    r .x18 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x20 = X.regs .x11

theorem heap_eq {p : Lprog (Op Reg) Reg} {X : Ctx} {L : Link} (hL : L.WF p)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hae : X.env.alloc = AllocEnv.image) :
    L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = BitVec.ofNat 64 X.env.alloc.heap := by
  rw [(hL.d_ALLOCATOR).trans hDA, hae]; rfl

set_option rv_sym.heap true in
/-- **The frame's allocation** (label 0). -/
theorem s0 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k2 : AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m) : AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  unfold AtV
  rv_symTH hp stop [2] with [hL]
  exact k2

set_option rv_sym.heap true in
/-- **The prologue** (labels 1 to 20, 148): the saves, `n` and `16 n`; with no claim to label 149, else to 21. -/
theorem s1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (hcl : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b))
    (k42 : ∀ r, R42 X r → AtV p i Q ret top rest 42 r (proM X))
    (k298 : ∀ r, X.cs.length = 0 → r .x2 = X.sp → r .x8 = BitVec.ofNat 64 X.cs.length → r .x10 = X.regs .x10 →
      r .x18 = BitVec.ofNat 64 X.env.alloc.heap → r .x19 = 8#64 → AtV p i Q ret top rest 298 r (proM X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m := by
  obtain ⟨hlo, hhi⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hsp : X.sp.toNat = top.toNat - 192 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 192) rfl (by omega)
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hn := len_lt hcl
  obtain ⟨e8, ew, es⟩ := env_w hP
  have w8 : inWindow (X.regs .x10 + 8#64) 8 = true := by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have ld8 := sv_get hlo hhi (X := X) (a := X.regs .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [hP.2.2.2.1] at ld8
  unfold sv at ld8
  have hDA := heap_eq (X := X) hL F.hDA hae
  have hsh := shl4 hn
  clear hP ew es e8 hcl
  replace ld8 := fun (_ : True) => ld8
  unfold AtV
  rv_symTH hp stop [42, 298] with [hL]
  · exact w8
  all_goals replace ld8 := ld8 trivial
  all_goals rw [ld8] at hc
  · have h0 : X.cs.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simpa using this
    simp only [ld8, hsh]
    refine k298 _ h0 ?_ ?_ ?_ ?_ ?_ <;> simp [Lprog.updReg_apply, hDA]
  · have h0 : 0 < X.cs.length := by
      rcases Nat.eq_zero_or_pos X.cs.length with h | h
      · exact absurd (by rw [h]) hc
      · exact h
    simp only [ld8, hsh]
    refine k42 _ ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Lprog.updReg_apply, hDA]

set_option rv_sym.heap true in
/-- **The weights' buffer** (labels 21 to 46, 194, 195): `allocate_first_fit(ALLOC + 8, 8, 16 n)`, its failure to
`halt`, `used += size`, the loop's slots; to the loop's head at claim 0. -/
theorem s2 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (hcl : X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b))
    (g : LHeap) (hAt : AllocAt X.env.alloc X.m g X.live) (hhi0 : g.list.hi ≤ X.τ)
    (k118 : ∀ wp bW r M, CLAt X 0 wp [] bW r M → AtV p i Q ret top rest 118 r M) (r : Reg → Word) (hr : R42 X r) :
    AtV p i Q ret top rest 42 r (proM X) := by
  obtain ⟨hlo, hhi⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hsp : X.sp.toNat = top.toNat - 192 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 192) rfl (by omega)
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hn := len_lt hcl
  obtain ⟨e8, ew, es⟩ := env_w hP
  have w0 : inWindow (X.regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have ha := F.hA.site hae (g := g) (lv := X.live) hhi0 hA8
  have hHt := F.hH
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have hl := X.env.layout
  have hAS : AllocAtS X.env (proM X) g X.live := ⟨allocAt_keep hAt (pro_stk hlo hhi) fun a ha => by
    unfold StkW at ha; omega⟩
  have h16 : (BitVec.ofNat 64 (16 * X.cs.length)).toNat = 16 * X.cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode : (proM X).code = X.m.code := by unfold proM sv; simp only [MachineState.code_setMem]
  have hWM : WindowsH X.env top (proM X) := hW.after hcode
  have hStP : X.env.Static (proM X) := (pro_fr hlo hhi hS0 (r := r) hr.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨h0, hR⟩ := hr
  have hkeep := fun (_ : True) => And.intro hP (And.intro hcl (And.intro hS0 hAt))
  clear hP ew es e8 hcl hS0 hl
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [118] with [hL] using [ha, hHt]
  · exact w0
  · rw [h16, show (8#64 : Word).toNat = 8 from rfl]; omega
  · -- the allocation failed: `halt`
    rw [h16, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have e64 := at_toNat hlo hhi (o := 64) (by omega)
    have hnz := AffErr.of_eq hret1_16 (w := X.sp + 72#64) (by rw [at_toNat hlo hhi (o := 72) (by omega), e64]) hc
    obtain ⟨-, -, -, hAt⟩ := hkeep trivial
    intro fr st r' m' h10 hac
    exact hS fr st r' m' ⟨h10, .inl (room_of_buf (stop_buf hAt.1 hhi0 h0 hnz))⟩ hac
  · -- the allocation returned: the loop's head at claim 0
    rw [h16, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have e64 := at_toNat hlo hhi (o := 64) (by omega)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 72#64)
      (by rw [at_toNat hlo hhi (o := 72) (by omega), e64]) hc
    obtain ⟨hP, hcl, hS0, -⟩ := hkeep trivial
    exact k118 _ _ _ _ (cl_of hlo hhi hae hP hcl hS0 h0 hret1_14 hret1_17 hN (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..))

end B1

open B1 in
/-- **Part B1**: from C0, the prologue and the weights' buffer, to CL at claim 0, or with no claim to CT. -/
theorem b1_proof {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} :
    B1Goal env p i L n need := by
  intro X Q ret top rest hH kL kT r M h0
  obtain ⟨rfl, rfl, -, hcl, g, hAt, hhi⟩ := h0
  obtain ⟨hlo, hhi2⟩ := lohi hH
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hH.2.2.1.1.2.2.2.1.1.2
  have hS0 : X.env.Static X.m := hH.2.2.1.1.2.2.1
  exact s0 X Q ret top rest hH (s1 X Q ret top rest hH hcl (s2 X Q ret top rest hH hcl g hAt hhi kL)
    fun r h0 r2 r8 r10 r18 r19 => kT _ _ _ r _ (ct0_of hlo hhi2 hP hcl hS0 hAt hhi h0 r2 r8 r10 r18 r19))

/-- info: 'Rv64mc.ProofF.Whir.Closure1.b1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.Closure1.b1_proof

end Rv64mc.ProofF.Whir.Closure1
