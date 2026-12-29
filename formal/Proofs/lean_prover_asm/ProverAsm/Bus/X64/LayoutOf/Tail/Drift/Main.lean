module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Run
public import Bridge.ProverX64V3Clmul.Code.Verifier.PairDriftsortMain
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.PairDriftsortMain
import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Kit
import ProverAsm.Heavy

/-!
# `driftsort_main` on the 108 pairs in order

`sortedTo`: the scratch space of 256 elements is on the stack, so the function calls only `drift::sort`. With it, it
uses 4928 bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Main

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Verifier.PairDriftsortMain

set_option Elab.async false

@[expose] public section

def e0 : Cut2 := startC 4144 [(.rdi, 1728)] [] 53 [1]

/-- The length known. -/
def e1 : Cut2 := { e0 with regs := (.rsi, .lit 108) :: e0.regs }

/-- After the call of `drift::sort`. -/
def c53 : Cut2 where
  i := 53
  rs := e0.rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 7), (.r15, .lit 108)]
  words := [⟨0, 4144, 8, .var 16⟩, ⟨0, 4104, 8, .var 1⟩, ⟨0, 4112, 8, .var 12⟩, ⟨0, 4120, 8, .var 13⟩,
    ⟨0, 4128, 8, .var 14⟩, ⟨0, 4136, 8, .var 15⟩]
  ro := [1]
  dirty := [(0, 0, 4144)]

sym_walk wE := run code (jumpTable code) [] e1.i e1.S

theorem okC : callOk2 [] [] [] e1 c53 c53.rs.length wE.S0 [(0, 0, 4144)] [] [] = true := by decide +kernel

theorem ckC : callCk 4144 2 [] e1 c53 [] [] [] wE.S0 [(0, 0, 4144)] [] = true := by decide +kernel

sym_walk wR := run code (jumpTable code) [] c53.i c53.S

theorem ckR : retCk 4144 2 [] c53 wR.S0 [(0, 0, 4144)] = true := by decide +kernel

end

public section

/-- **`driftsort_main` meets its contract**, from the placed code of it and of `drift::sort`. -/
theorem sortedTo [Host] {Stp : MachineState → Prop} {rt : Runtime} {S k k' : Nat} (hp : Placed code k)
    (hp' : Placed ProverX64V3Clmul.Verifier.SortByClosure03.code k') (hS : 4928 ≤ S) : SortedTo Stp rt S := by
  intro ks σ m ⟨h, hl, hn, hs, hk⟩
  rw [show Kraken.label! sortLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := h.pm (F := 4144) (wl := []) (by omega) fun _ h ↦ nomatch h
  have hob : ObjOk (Pm.mk rt S 4144 σ m [] [] r0) [(.rdi, 1728)] [] := h.obj fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := []) (ret := 53) (ro := [1]) (cs := []) (bd := []) (P := fun _ _ ↦ True) C hob
    (fun _ h ↦ nomatch h) (by simp [CstOk]) (by simp) (by show 8 ≤ 4144; decide)
    fun _ _ ↦ trivial
  have hA : AtO (Pm.mk rt S 4144 σ m [] [] r0) k 2 [] e1 (fun _ ↦ []) (fun _ _ ↦ True) _ _ :=
    AtO.learnReg hA (r := .rsi) (v := .lit 108) (by
      apply BitVec.eq_of_toNat_eq
      rw [hl]
      rfl)
  refine Eventually.bind (p := fun st1 ↦ (∃ g', AtO (Pm.mk rt S 4144 σ m [] [] r0) k 2 [] c53 (fun _ ↦ [])
    (fun _ _ ↦ True) g' st1) ∨ Stp st1) ?_ fun st1 h ↦ h.elim (fun ⟨g', hB⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  · refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wE ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have e1 : reg st1.data .rdi = reg m .rdi := by
      have := reg_ptr hm (r := .rdi) (q := 1) 0 rfl (Env.base_eq (n := 1728) rfl)
      rw [this]
      exact BitVec.add_zero _
    have e2 : (reg st1.data .rsi).toNat = 108 := by
      rw [show reg st1.data .rsi = BitVec.ofNat 64 108 from hm.regs .rsi _ rfl]
      rfl
    have hob1 : objAt st1.data [(.rdi, 1728)] = objAt m [(.rdi, 1728)] := by
      simp only [objAt, List.map_cons, List.map_nil, e1]
    have hap : (objAt st1.data [(.rdi, 1728)]).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hob1 ▸ h.apart
    refine AtO.call (B := c53) (Sc := 784) (rest := []) (bl' := fun _ ↦ []) (P' := fun _ _ ↦ True) C hA hm hpc
      (runTo (Stp := Stp) (rt := rt) hp' le_rfl ks) okC ckC hS (fun a h ↦ h)
      (fun σ1 H hrt hsp ↦ ?_) fun σ1 d2 H _ ⟨σ2, came, E, hc⟩ ↦ ?_
    · have hw : ∀ b ∈ objAt st1.data [(.rdi, 1728)], b ∈ objAt m [(.rdi, 1728)] := fun b hb ↦ hob1 ▸ hb
      refine ⟨⟨hrt, H.df, ⟨_, H.live⟩, fun b hb ↦ ?_, hap, fun a ha ↦ (inRegions_nil ha).elim⟩,
        e2, hn, hs, fun i hi ↦ ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hob.each b (hw b hb)
        refine ⟨h1, h2, fun a ha ↦ ?_⟩
        obtain ⟨-, h5, h6, h7⟩ := h3 a ha
        exact ⟨H.kept h5, fun h ↦ h5 (H.own h), fun h ↦ h6 (C.callee_stack hsp hS h), h7⟩
      · rw [e1]
        exact ObjOk.word (b := (reg m .rdi, 1728)) hob rfl H (List.mem_singleton_self _)
          (by show 16 * i + 8 ≤ 1728; omega) (hk i hi)
    · have hc : came = [] := hc
      subst hc
      exact ⟨σ2, [], [], ⟨E.frame.mono (fun a h ↦ h.imp_right fun h ↦ (inRegions_nil h).elim) fun _ h ↦ h, E.saved,
        E.df, E.hole, E.live, E.new⟩, .rfl, .rfl, fun _ _ _ ↦ trivial⟩
  · refine At2.walk hp hB (cuts := []) (jt := jumpTable code) wR ⟨trivial, trivial⟩
      ⟨fun st2 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
    obtain ⟨a1, a2, σ2, E, -⟩ := AtO.ret C hB hm hpc ckR
    exact ⟨a1, a2, σ2, [], E, rfl⟩

end

#guard_axioms sortedTo

end ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Main
