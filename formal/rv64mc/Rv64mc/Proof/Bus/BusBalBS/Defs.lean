/-
  Rv64mc.Proof.Bus.BusBalBS.Defs

  `verify_bus_balance`'s (index 48) fifth no-abort contract (`specBS`), beside `BusBalBC.specBC`: the same
  precondition and budget, and a postcondition adding, unless `Err`, that every claim's point lies apart from the
  claims' buffer (`PostS`). `walk` (42) pushes the tables' claims into that buffer's spare capacity and then reads the
  bus claims, so it needs their points kept by those pushes.

  The claims are built in part A: the first two copied by `From` into a buffer allocated after their points, the
  third and the fourth each made by the claim closure (its point allocated after the buffer) into the temporary at
  `sp + 0x2c8`, then pushed, `grow_one` moving the claims (their points allocated before) into a buffer allocated
  after them. So each point ends at or below the buffer (`PtA`'s third case) or starts at or above its end (the
  fourth). `SP top n` is that for the first `n` claims, read from the claims' words (`keepJ_SP`), so parts B and C
  carry it as `BusBalBC`'s join parameter; `TS` is that for the temporary's claim.

  ## Main definitions

  * `PtA`, `SepAt`, `SP`, `TS`, `PostS`, `PostBS`, `specBS`, `FInvBS`, `CcPostS`
  * `PartAS`, `OkStmtS`, `FinStmtS`

  ## Main results

  * `keepJ_and`, `keepJ_SP`, `ptEnd`, `bufEnd`, `fr_pl`, `ptA_below`, `ptA_above`, `pl_copy`, `sp_grown`, `cc_sealedS`
-/

import Rv64mc.Proof.Bus.BusBalBC.ADefs

namespace Rv64mc.Proof.Bus.BusBalBS

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PA
open Rv64mc.Proof.Bus.BusBalBX (PostBX OInvBX FInvBX)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusBalBC

/-! ## The points apart from the claims' buffer -/

/-- **The point of the claim at `c` apart from the buffer `[q, q + 48 cap)`**: the buffer or the point empty, or
    the point ending at or below `q`, or starting at or above the buffer's end. -/
def PtA (M : MachineState) (c q : Word) (cap : Nat) : Prop :=
  cap = 0 ∨ (vecLen M c).toNat = 0 ∨ (vecPtr M c).toNat + 16 * (vecLen M c).toNat ≤ q.toNat ∨
    q.toNat + 48 * cap ≤ (vecPtr M c).toNat

/-- **The first `n` claims' points** of the `Vec<ColumnClaim>` at `a` apart from its buffer. -/
def SepAt (M : MachineState) (a : Word) (n : Nat) : Prop :=
  ∀ j, j < n → PtA M (vecPtr M a + BitVec.ofNat 64 (48 * j)) (vecPtr M a) (vecCap M a).toNat

/-- **The first `n` claims at the header `sp + 0x1f8`**, at most its length, apart from their buffer. -/
def SP (top : Word) (n : Nat) (M : MachineState) : Prop :=
  n ≤ (vecLen M (clH top)).toNat ∧ (vecPtr M (clH top)).toNat + 48 * n < 2 ^ 64 ∧ SepAt M (clH top) n

/-- **The temporary's claim** (`sp + 0x2c8`) apart from the claims' buffer. -/
def TS (top : Word) (M : MachineState) : Prop :=
  PtA M (top + 18446744073709551176#64) (vecPtr M (clH top)) (vecCap M (clH top)).toNat

/-- **The postcondition's addition**: unless `sret` holds `Err`, the result's claims' points apart from their
    buffer. -/
def PostS (_env : Env) (regs : Reg → Word) (_m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 → SepAt m' (regs .x10) (vecLen m' (regs .x10)).toNat

/-- The fifth postcondition with no abort: `BusBalBC.PostBC` and `PostS`. -/
def PostBS (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostBC env regs m r' m' ∧ PostS env regs m m'

/-- **`verify_bus_balance` with no abort, its claims apart from their buffer**: `PreB` to `PostBS`. -/
def specBS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostBS env) Out

/-- **At the epilogue** (instruction 69): `FInvBC` and `PostS`. -/
def FInvBS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInvBC env ret top regs m R M ∧ PostS env regs m M

/-! ## Keeping -/

theorem keepJ_and {top : Word} {J J' : MachineState → Prop} (h : KeepJ top J) (h' : KeepJ top J') :
    KeepJ top (fun M => J M ∧ J' M) :=
  fun M M' ⟨a, b⟩ hk => ⟨h M M' a hk, h' M M' b hk⟩

/-- **`SP` reads only the claims' words.** -/
theorem keepJ_SP {top : Word} {n : Nat} (ht : 1152 ≤ top.toNat) : KeepJ top (SP top n) := by
  intro M M' ⟨hl, hb, hc⟩ hk
  have e : ∀ c, c < 24 → (clH top + BitVec.ofNat 64 c).toNat = (clH top).toNat + c := fun c hc => by
    rw [toNat_add_ofNat (by rw [clH_toNat ht]; omega)]
  have hh : ∀ c, c < 24 → M'.getMem (clH top + BitVec.ofNat 64 c) = M.getMem (clH top + BitVec.ofNat 64 c) :=
    fun c hc => hk _ (.inl ⟨by rw [e c hc]; omega, by rw [e c hc]; omega⟩)
  have hp : vecPtr M' (clH top) = vecPtr M (clH top) := hh 8 (by omega)
  have hn : vecLen M' (clH top) = vecLen M (clH top) := hh 16 (by omega)
  have hcp : vecCap M' (clH top) = vecCap M (clH top) := hh 0 (by omega)
  refine ⟨by rw [hn]; exact hl, by rw [hp]; exact hb, fun j hj => ?_⟩
  have hb' : ∀ d, d < 48 → (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d).toNat =
      (vecPtr M (clH top)).toNat + 48 * j + d := fun d hd => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ d, d < 48 → M'.getMem (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) =
      M.getMem (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 d) := fun d hd =>
    hk _ (.inr ⟨by rw [hb' d hd]; omega, by rw [hb' d hd]; omega⟩)
  have h1 : vecPtr M' (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j)) =
      vecPtr M (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j)) := hw 8 (by omega)
  have h2 : vecLen M' (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j)) =
      vecLen M (vecPtr M (clH top) + BitVec.ofNat 64 (48 * j)) := hw 16 (by omega)
  unfold PtA
  rw [hp, hcp, h1, h2]
  exact hc j hj

/-! ## Where a point lies -/

variable {env : Env}

/-- **A vector's elements below `NEXT`**, unless none. -/
theorem ptEnd {X : MachineState} {c : Word} (h : VecT env X c 16) :
    (vecLen X c).toNat = 0 ∨ (vecPtr X c).toNat + 16 * (vecLen X c).toNat ≤ (env.next X).toNat := by
  rcases (Layout.FormReprT.vecT_buf h).1 with h0 | ⟨-, hL, -⟩
  · exact .inl h0
  · unfold Env.Live at hL; exact .inr (by rw [Nat.mul_comm]; exact hL)

/-- **A vector's buffer below `NEXT`**, unless of capacity `0`. -/
theorem bufEnd {X : MachineState} {a : Word} {s : Nat} (h : VecT env X a s) :
    (vecCap X a).toNat = 0 ∨ (vecPtr X a).toNat + s * (vecCap X a).toNat ≤ (env.next X).toNat := by
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := h
  rw [Runtime.GrowAmortized.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq] at h3
  rcases h3 with h0 | ⟨-, hL, -⟩
  · exact .inl h0
  · unfold Env.Live at hL; exact .inr (by rw [Nat.mul_comm]; exact hL)

/-- **A header's pointer and length kept** by `FR` over its words. -/
theorem fr_pl {a b : Nat} {X Y : MachineState} {S : Word} (h : FR a b X Y) (hl : S.toNat + 24 < 2 ^ 64)
    (h1 : a ≤ S.toNat) (h2 : S.toNat + 24 ≤ b) : vecPtr Y S = vecPtr X S ∧ vecLen Y S = vecLen X S := by
  refine ⟨?_, h.len hl h1 h2⟩
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
  exact h _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

/-- **A point allocated before the buffer**: its words those of a vector at `X`, the buffer at or above `NEXT X`. -/
theorem ptA_below {X Y : MachineState} {c c' q : Word} {cap : Nat} (h : VecT env X c 16)
    (hp : vecPtr Y c' = vecPtr X c) (hl : vecLen Y c' = vecLen X c) (hq : (env.next X).toNat ≤ q.toNat) :
    PtA Y c' q cap := by
  unfold PtA
  rw [hp, hl]
  rcases ptEnd h with h0 | h0
  · exact .inr (.inl h0)
  · exact .inr (.inr (.inl (by omega)))

/-- **A point allocated after the buffer**: fresh since `X`, the buffer below `NEXT X`. -/
theorem ptA_above {X Y : MachineState} {c q : Word} {cap : Nat}
    (h : (vecLen Y c).toNat = 0 ∨ env.Fresh X Y (vecPtr Y c) ((vecLen Y c).toNat * 16))
    (hq : cap = 0 ∨ q.toNat + 48 * cap ≤ (env.next X).toNat) : PtA Y c q cap := by
  unfold PtA
  rcases hq with hq | hq
  · exact .inl hq
  rcases h with h | ⟨h1, -⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (by omega)))

/-- **A claim's point words copied** byte by byte from `s` to `d`, claim `i` within them. -/
theorem pl_copy {X Y : MachineState} {d s : Word} {n i : Nat}
    (hb : ∀ k, k < n → Y.getByte (d + BitVec.ofNat 64 k) = X.getByte (s + BitVec.ofNat 64 k))
    (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (hi : 48 * i + 48 ≤ n)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64) :
    vecPtr Y (d + BitVec.ofNat 64 (48 * i)) = vecPtr X (s + BitVec.ofNat 64 (48 * i)) ∧
      vecLen Y (d + BitVec.ofNat 64 (48 * i)) = vecLen X (s + BitVec.ofNat 64 (48 * i)) := by
  have e : ∀ a : Word, ∀ c, a + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (48 * i + c) :=
    fun a c => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, ?_⟩
  · show Y.getMem (_ + BitVec.ofNat 64 8) = X.getMem (_ + BitVec.ofNat 64 8)
    rw [e d 8, word_copy hb hd hs (by omega) (by omega) hdn hsn, ← e s 8]
  · show Y.getMem (_ + BitVec.ofNat 64 16) = X.getMem (_ + BitVec.ofNat 64 16)
    rw [e d 16, word_copy hb hd hs (by omega) (by omega) hdn hsn, ← e s 16]

/-- **`SP` across a grow** of the claims' buffer: the claims (their points allocated before) copied into a block
    allocated after. -/
theorem sp_grown {X Y : MachineState} {top : Word} {n need : Nat} (hCl : ClaimsT env X (clH top))
    (hn : n ≤ (vecLen X (clH top)).toNat) (hcap : n ≤ (X.getMem (rvCapAt (clH top))).toNat)
    (hG : Grown env X Y (clH top) need 48) (hd : (vecPtr Y (clH top)).toNat % 8 = 0)
    (hs : (vecPtr X (clH top)).toNat % 8 = 0) (hdn : (vecPtr Y (clH top)).toNat + 48 * n < 2 ^ 64)
    (hsn : (vecPtr X (clH top)).toNat + 48 * n < 2 ^ 64) (hlen : vecLen Y (clH top) = vecLen X (clH top)) :
    SP top n Y := by
  obtain ⟨-, ⟨hq, -⟩, hby⟩ := hG
  rw [Runtime.GrowAmortized.rvPtrAt_eq] at hby hq
  have hby' : ∀ k, k < 48 * n → Y.getByte (vecPtr Y (clH top) + BitVec.ofNat 64 k) =
      X.getByte (vecPtr X (clH top) + BitVec.ofNat 64 k) := fun k hk => by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hby k (by have := Nat.mul_le_mul_right 48 hcap; omega)
  refine ⟨by rw [hlen]; exact hn, hdn, fun j hj => ?_⟩
  obtain ⟨e1, e2⟩ := pl_copy hby' hd hs (i := j) (by omega) hdn hsn
  exact ptA_below (hCl.2 j (by omega)) e1 e2 (by rw [Runtime.VecHdrT.vecPtr_eq]; exact hq)

/-! ## The claim closure with its point's freshness -/

/-- After the claim closure with no abort, sealed: `CcPostC`, and its point fresh since the call unless empty. -/
@[irreducible] def CcPostS (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CcPostC env ret top regs m r M' r' m' ∧
    ((r .x13).toNat = 0 ∨ env.Fresh M' m' (vecPtr m' (r .x10)) ((r .x13).toNat * 16))

/-- **The claim closure's contract with no abort at its calls, with its point's freshness**, from `CcPreB` to
    `CcPostS`. -/
theorem cc_sealedS {ret top : Word} {regs : Reg → Word} {m : MachineState} {p : Lprog (Op Reg) Reg}
    {j needC : Nat} (hcc : CcW env p j needC) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CcPreB env ret top regs m) (CcPostS env ret top regs m)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) := by
  have h1 := cc_sealedC (ret := ret) hcc hC hlim htop
  have h2 : HoldsT env p j needC (CcPreB env ret top regs m)
      (fun r M' _ m' => (r .x13).toNat = 0 ∨ env.Fresh M' m' (vecPtr m' (r .x10)) ((r .x13).toNat * 16))
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) (Stop := AbortStop) := by
    refine HoldsT.mono_stop (Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ r M' r' m' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
        ⟨⟨ha, hf, hst, hP.1.2.2.1⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)) fun _ _ _ _ _ h => h.elim
    unfold CcPreB at hcp
    obtain ⟨hcp', hfit⟩ := hcp
    unfold CcPre at hcp'
    obtain ⟨e2, ⟨l1, l2, al⟩, hb, hB⟩ := hcp'
    obtain ⟨hwS, hoS, -, -⟩ := frs hC.tO hB hlim htop (a := r .x10) (n := 48) l1 (by omega)
    refine ⟨?_, hfit⟩
    unfold ColumnClaimT.ClaimPreT
    rw [e2]
    exact ⟨hoS, hwS, al, hb⟩
  exact (h1.and_post h2).mono (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ =>
    ⟨⟨ha, hf, hs, by unfold CcPostS; exact hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-! ## The parts' statements -/

/-- **Part A with the claims apart from their buffer**: from the prologue (pc 28) to `C2InvB` (pc 532) with the
    claims `JCl` and `SP` of all four. -/
def PartAS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → ErrCont env p i Q ret top rest regs m →
    Cont p i Q ret top rest 532 (fun R M => C2InvB env ret top regs m R M ∧ (JCl m (regs .x11) top M ∧ SP top 4 M)) →
    Cont p i Q ret top rest 28 (fun R M => EInv env ret top regs m R M ∧ TXB env regs m 0 M)

/-- **Part D, the result's stores with the claims apart**: from `OInvBX`, `JCl` and `SP` (pc 1686) to `FInvBS`. -/
def OkStmtS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvBS env ret top regs m) →
    Cont p i Q ret top rest 1686
      (fun R M => OInvBX env ret top regs m R M ∧ (JCl m (regs .x11) top M ∧ SP top 4 M))

/-- **Part D, the epilogue**: from `FInvBS` (pc 138) to the return with `PostBS`. -/
def FinStmtS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ r' m', HoldsT.post env (PostBS env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Cont p i Q ret top rest 138 (FInvBS env ret top regs m)

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.keepJ_SP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.keepJ_SP

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.cc_sealedS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.cc_sealedS
