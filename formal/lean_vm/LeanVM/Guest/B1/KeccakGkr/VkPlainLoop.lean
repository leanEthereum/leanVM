/-
  LeanVM.Guest.B1.KeccakGkr.VkPlainLoop

  The opening's loop reads, but by its token loads, only its records' data words, the stream's words of its rounds,
  the point's and the instance's coordinates and the last claim's point.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.OpenLoopKS
public import LeanVM.Guest.B1.Common.MonoP
public import LeanVM.Guest.Memory.RetokPlain
import LeanVM.Guest.B1.Common.PlainKid
import LeanVM.Guest.B1.Tables.VtLoopKSpec
import LeanVM.Guest.B1.KeccakGkr.OpenLoop
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import Mathlib.Tactic.Ring

/-!
# The opening's loop's plain reads

Iteration `j` of `verify_keccak_loop0` (records from `OB`, record `j`'s second word the stream's cursor
`curE + lcur 12 + 8 + 2j`) loads, but its token loads, record `j`'s words `1 ..= 4`, record `j + 1`'s words
`1 ..= 4` (offsets `6 ..= 9`), the cursor's two words, the point's coordinate `4 + j`, the last claim's point's
coordinate `j` and the instance's coordinate `4 + j` (`lp0_plainLoads`, by the kernel). `loop0_readsIn`: so does
the loop's tree, iterations `0 ..< τ - 4` (`lp0Reg`); `loop0_completeKP`: the loop complete with those reads.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The loop's loads but its token loads: through the record (`10`) at `1 ..= 4` and `6 ..= 9`, the cursor (`12`)
at `0`, `1`, the point (`25`), the last claim's point (`36`) and the instance (`41`) at `0`. -/
theorem lp0_plainLoads : (B2C.lAtoms (fn% «verify_keccak_loop0»).body).all (fun a => match a with
    | .load d p off => guestTk fn_idx% «verify_keccak_loop0» d ||
        (p == .n 10 && (Nat.ble 1 off && Nat.ble off 4 || Nat.ble 6 off && Nat.ble off 9)) ||
        (p == .n 12 && Nat.blt off 2) || ((p == .n 25 || p == .n 36 || p == .n 41) && off == 0)
    | .hint _ | .frameAddr .. => false
    | _ => true) = true := by decide +kernel

/-- The atoms giving the point's, the last claim's point's and the instance's pointers are on the loop's spine. -/
theorem lp0_ptr_spine : [Atom.mul (.n 25) (.n 4) (.n 0), .mul (.n 36) (.n 5) (.n 0), .mul (.n 41) (.n 6) (.n 0)].all
    (fun a => (Bridge.spine (fn% «verify_keccak_loop0»).body).contains a) = true := by decide +kernel

namespace VkData

variable {D : VkData}

/-- **An iteration's pointers**: iteration `j < τ - 4`, its record's, its cursor, the point's, the last claim's
point's and the instance's. -/
def L0V (D : VkData) (OB curE zvE LB rhoE : ℕ) (g : FnId) (σ : Val) : Prop :=
  g = fn_idx% «verify_keccak_loop0» ∧ ∃ j < D.τ - 4, σ (.n 10) = ptr OB * gen ^ (5 * j) ∧
    σ (.n 12) = ptr (curE + D.lcur 12 + 8 + 2 * j) ∧ σ (.n 25) = ptr zvE * gen ^ 4 * gen ^ j ∧
    σ (.n 36) = ptr LB * gen ^ j ∧ σ (.n 41) = ptr rhoE * gen ^ 4 * gen ^ j

/-- **Every iteration has its pointers**, the loop from iteration `j` on, `d + 1` iterations left. -/
theorem loop0_everyV (h : D.Ok) {rd : Reader} {OB curE rhoE zvE tbE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.τ - 4 → t.name = fn_idx% «verify_keccak_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB,
        ptr rhoE * gen ^ 4] rets → t.Every (D.L0V OB curE zvE LB rhoE) := by
  have hτ := h.1
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [find_openLoop, Option.some.injEq] at hf
    subst hf
    rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    obtain ⟨l12, -, -, -, e47, e49⟩ := loop0_facts hw hes
    obtain ⟨m1, -, -, -⟩ := D.open_words_at h hm (j := j) (by omega)
    have h10 : σ (.n 10) = ptr OB * gen ^ (5 * j) := by
      rw [loop0_rec hw hes, p2, p0, ← pow_mul, mul_comm j 5]
    rw [p2, p0] at l12
    have v12 := loadHolds_unique l12 m1
    have hm' := List.all_eq_true.mp lp0_ptr_spine
    have hh : ∀ a ∈ [Atom.mul (.n 25) (.n 4) (.n 0), .mul (.n 36) (.n 5) (.n 0), .mul (.n 41) (.n 6) (.n 0)],
        a.Holds rd σ := fun a ha =>
      hes (.atom a) (Bridge.spine_on_path _ hw a (List.contains_iff_mem.mp (hm' a ha)))
    have e25 : σ (.n 25) = σ (.n 4) * σ (.n 0) := hh (.mul (.n 25) (.n 4) (.n 0)) (by simp)
    have e36 : σ (.n 36) = σ (.n 5) * σ (.n 0) := hh (.mul (.n 36) (.n 5) (.n 0)) (by simp)
    have e41 : σ (.n 41) = σ (.n 6) * σ (.n 0) := hh (.mul (.n 41) (.n 6) (.n 0)) (by simp)
    have hq : D.L0V OB curE zvE LB rhoE fn_idx% «verify_keccak_loop0» σ :=
      ⟨rfl, j, by omega, h10, v12, by rw [e25, p4, p0], by rw [e36, p5, p0], by rw [e41, p6, p0]⟩
    have hw' := hw
    rw [loop0_body_eq, walk_straight σ [] _ loop0_straight, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ loop0_straight).2.2.2, loop0_callS] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    rw [Tree.every_node]
    refine ⟨hq, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h47 : σ (.n 47) = 0
      · simp only [h47, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Tree.every_phantom
      · simp only [h47, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e49, p0, ← pow_succ, p1, p2, p3, p4, p5, p6] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e47, p0, p1]; exact loop_last (by omega)) h47
    · exact hk.2.2.elim

/-- **The loop's reads**: iterations `j < τ - 4`, record `j`'s data words and record `j + 1`'s from `OB`, the
cursor's two words, the point's coordinate `4 + j` at `zvE`, the last claim's point's `j` at `LB`, the instance's
`4 + j` at `rhoE`. -/
def lp0Reg (D : VkData) (OB curE zvE LB rhoE : ℕ) (i : ℕ) : Prop :=
  ∃ j < D.τ - 4, (∃ off, ((1 ≤ off ∧ off ≤ 4) ∨ (6 ≤ off ∧ off ≤ 9)) ∧ i = OB + 5 * j + off) ∨
    (∃ off < 2, i = curE + D.lcur 12 + 8 + 2 * j + off) ∨ i = zvE + 4 + j ∨ i = LB + j ∨ i = rhoE + 4 + j

/-- **An iteration reads in `lp0Reg`**, its events by kind. -/
theorem lp0_node_reads {OB curE zvE LB rhoE : ℕ} {σ : Val}
    (hq : D.L0V OB curE zvE LB rhoE fn_idx% «verify_keccak_loop0» σ)
    (hsh : ∀ e ∈ (Memory.Tree.node fn_idx% «verify_keccak_loop0» σ [] []).events coreProgram,
      e.PlainShaped (guestTk fn_idx% «verify_keccak_loop0») σ) :
    ∀ e ∈ (Memory.Tree.node fn_idx% «verify_keccak_loop0» σ [] []).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «verify_keccak_loop0») σ, ∃ i, A = addressOfIndex i ∧
        D.lp0Reg OB curE zvE LB rhoE i := by
  obtain ⟨-, j, hj, h10, h12, h25, h36, h41⟩ := hq
  have hw := walk_straight σ [] _ loop0_straight
  rw [← loop0_body_eq] at hw
  have hat := Tables.path_atoms_all hw lp0_plainLoads
  rw [Memory.events_node find_openLoop hw]
  intro e he A hA
  have hat' : ∀ a, e = .atom a → _ := fun a ha => hat a (by subst ha; exact he)
  rcases hsh e (by rwa [Memory.events_node find_openLoop hw]) A hA with hl | hh | ⟨p, r, rs, hr, -⟩
  · cases e with
    | atom a =>
      cases a with
      | load d p off =>
        have hd : guestTk fn_idx% «verify_keccak_loop0» d = false := by
          cases hd' : guestTk fn_idx% «verify_keccak_loop0» d
          · rfl
          · simp [Ev.plainAddrs, hd'] at hA
        simp only [Ev.loadAddr?, Option.toList_some, List.mem_singleton] at hl
        subst hl
        have hc := hat' _ rfl
        simp only [hd, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq,
          Nat.ble_eq] at hc
        rcases hc with ((⟨rfl, ho⟩ | ⟨rfl, ho⟩) | ⟨(rfl | rfl) | rfl, rfl⟩)
        · exact ⟨OB + 5 * j + off, by rw [h10, ptr_addr], j, hj, Or.inl ⟨off, by omega, rfl⟩⟩
        · exact ⟨curE + D.lcur 12 + 8 + 2 * j + off, by rw [h12]; exact addr_gpow _ _, j, hj,
            Or.inr (Or.inl ⟨off, ho, rfl⟩)⟩
        · exact ⟨zvE + (4 + j) + 0, by rw [h25, mul_assoc, ← pow_add, ptr_addr], j, hj,
            Or.inr (Or.inr (Or.inl (by omega)))⟩
        · exact ⟨LB + j + 0, by rw [h36, ptr_addr], j, hj, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
        · exact ⟨rhoE + (4 + j) + 0, by rw [h41, mul_assoc, ← pow_add, ptr_addr], j, hj,
            Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
      | _ => simp [Ev.loadAddr?] at hl
    | _ => simp [Ev.loadAddr?] at hl
  · cases e with
    | atom a =>
      cases a with
      | hint h' => exact absurd (hat' _ rfl) (by simp)
      | _ => simp [Ev.hintAddrs] at hh
    | _ => simp [Ev.hintAddrs] at hh
  · simp only [List.mem_singleton] at hr
    exact absurd (hat' _ hr.symm) (by simp)

/-- **The loop's tree reads in `lp0Reg`**, iterations `0 ..< τ - 4`. -/
theorem loop0_readsIn (h : D.Ok) {rd : Reader} {OB curE rhoE zvE tbE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) {t : Tree} {rets : List E}
    (hn : t.name = fn_idx% «verify_keccak_loop0»)
    (hv : t.Valid coreProgram rd [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB,
      ptr rhoE * gen ^ 4] rets) :
    ∀ A ∈ t.plainAddrs coreProgram guestTk, ∃ i, A = addressOfIndex i ∧ D.lp0Reg OB curE zvE LB rhoE i := by
  have hτ := h.1
  have hE := D.loop0_everyV h hm (D.τ - 5) 0 t (by omega) hn (by rw [pow_zero]; exact hv)
  exact readsIn_of_every _ ((hE.and (plainShapedAll guestTk rd _ _ _ hv)).mono fun f _ hh => by
    obtain ⟨hq, hs⟩ := hh
    have hf := hq.1
    subst hf
    exact lp0_node_reads hq hs)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The opening's loop, complete** (`loop0_completeKS`), its trees also reading, but by their token loads, only in
`lp0Reg`. -/
theorem loop0_completeKP (h : D.Ok) {KC : ℕ}
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (κ OB curE rhoE zvE tbE LB : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak_loop0»
      [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
        (LB, (D.layer 11).chs (firstOf 11))]
      [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB, ptr rhoE * gen ^ 4]
      (Returns []) (fun rd t => (exKT rd t ∧ t.KSpecHs coreProgram guestTk (D.openCells OB) (fun _ _ => True) ∧
        (∀ i < D.τ - 4, ∃ b, (b, addressOfIndex (OB + 5 * (i + 1))) ∈ t.accs coreProgram guestTk) ∧
        t.val (.n 2) = ptr OB ∧
        t.accs coreProgram guestTk = rndAccs (fun i ↦ addressOfIndex (OB + 5 * i)) 0 (D.τ - 4)) ∧
        t.PlainIn coreProgram guestTk (D.lp0Reg OB curE zvE LB rhoE))
      ((D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0») :=
  (D.loop0_completeKS (cert := cert) h hC κ OB curE rhoE zvE tbE LB).andM fun _ _ _ _ hm hn hv _ A hA =>
    Or.inl (D.loop0_readsIn h hm hn hv A hA)

end VkData

end
end LeanVM.Guest.B1.VerifySub
