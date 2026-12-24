module

public import ProverAsm.Bus.X64.LeafLayout.Copy
public import ProverAsm.Bus.X64.LeafLayout.Start
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeafLayout.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout

/-!
# `leaf::layout`: after `malloc`

`pm_step`: a null buffer ends at `handle_error`; else the copy starts, in its vector loop (`v16`) from `17` blocks,
its four-block loop (`v4`) from `5`, its scalar loop (`v1`) below.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine base17 and64 eq64)
open ProverX64V3Clmul.Bus.LeafLayout

set_option Elab.async false

@[expose] public section

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

/-- `remOf m n` (`and $(m - 1)`, `cmovne` over `m`), `n` in RBX. -/
def remS (a b : Nat) : Sym :=
  .ite (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 3)) (.lit a)) (.lit 0)).not
    (.bin .and .W32 (.un .trunc .W32 (.var 3)) (.lit a)) (.lit b)

/-- The buffer's first word. -/
def dst0 : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 (.lit 0) (.lit 8))

/-- The edge from `pm` to `v16`: nothing copied, the loop's end and remainder. -/
def σP16 : List (Nat × Sym) :=
  [(24, .lit 0), (25, .bin .sub .W64 (.var 3) (remS 15 16)), (27, remS 15 16),
    (26, .bin .add .W64 (.var 4) (.lit 624)), (22, .var 4), (23, dst0)]

/-- The edge from `pm` to `v4`: nothing copied, the loop's end. -/
def σP4 : List (Nat × Sym) :=
  [(24, .lit 0), (25, .bin .sub .W64 (.var 3) (remS 3 4)), (26, .bin .add .W64 (.lit 144) (.var 4)),
    (22, .var 4), (23, dst0)]

/-- The edge from `pm` to `v1`: nothing copied. -/
def σP1 : List (Nat × Sym) :=
  [(24, .lit 0), (26, .bin .add .W64 (.lit 24) (.var 4)), (22, .bin .add .W64 (.lit 24) (.var 4)), (23, dst0)]

theorem remOf_pos (m n : Nat) (hm : 0 < m) : 0 < remOf m n ∧ remOf m n ≤ m := by
  unfold remOf; split
  · omega
  · exact ⟨by omega, Nat.le_of_lt (Nat.mod_lt _ hm)⟩

theorem remOf_le {m n : Nat} (hn : m ≤ n) : remOf m n ≤ n := by
  unfold remOf; split
  · exact hn
  · exact Nat.mod_le _ _

theorem remOf_dvd (m n : Nat) : (n - remOf m n) % m = 0 := by
  unfold remOf; split
  · rename_i h; exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [h, Nat.mod_self])
  · exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_mod])

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- **After `malloc`**: a null buffer ends at `handle_error`; else one of the copy's loops. -/
theorem pm_step (hp : Placed code k) (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 bs) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 bs m0 st' ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v16 (PV16 rt σ0 m0 bs) g' st') ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v4 (PV4 rt σ0 m0 bs) g' st') ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v1 (PV1 rt σ0 m0 bs) g' st') st := by
  obtain ⟨hdf, h20, hnpos, σ1, hrt, hcase⟩ := hA.p
  have hrtp := pre_rt hpre
  have hn40 := len40 hpre
  have h3 : (g 3).toNat = bs.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval
      (pm.envAt k g st.data) = c → c = false → BufAt rt σ0 m0 bs.length σ1 g st.data := fun h hc => by
    subst hc
    have : (BinOp.apply .and .W64 (g 21) (g 21) == 0#64) = false := by
      simpa [SBool.eval, Sym.eval, eq64] using h
    have hz : g 21 ≠ 0#64 := by simpa [and64] using this
    exact (hcase.resolve_left fun h => hz h.1).2
  -- a leaf to a loop: the buffer kept, its first words region 5
  have hleaf : ∀ {s' : MachineState} {Sy : SState}, Match (pm.envAt k g st.data) Sy s'.data →
      writesWithin Sy [] = true → BufAt rt σ0 m0 bs.length σ1 g st.data →
      BufAt rt σ0 m0 bs.length σ1 g s'.data ∧ Kept m0.dmem s'.data.dmem := fun {s'} {Sy} hm hw hbuf => by
    have hk : Kept st.data.dmem s'.data.dmem := hm.kept_ro hA.wf
    exact ⟨⟨rtAt_leaf (lim := []) hrtp hS hA rfl hm hw (by decide) hbuf.1, hbuf.2.1, hbuf.2.2.1.kept hk,
      hbuf.2.2.2⟩, hA.kept.trans hk⟩
  have e23 : BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) =
      g 21 + BitVec.ofNat 64 (8 * 0) := dst_eval (by rfl) (by decide)
  have hrsi0 : reg m0 .rsi = reg m0 .rsi + BitVec.ofNat 64 (40 * 0 + 0) := (BitVec.add_zero _).symm
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · -- the vector loop
    have h17 : ¬ bs.length < 17 := by simpa [SBool.eval, Sym.eval, ult_iff, h3] using hc.1
    have hbuf := hz hc.2.2.1 rfl
    obtain ⟨hbuf', hk0⟩ := hleaf hm (by decide +kernel) hbuf
    have hr := remOf_pos 16 bs.length (by decide)
    have hrl := remOf_le (m := 16) (show 16 ≤ bs.length by omega)
    have hrem : (remS 15 16).eval (pm.envAt k g st.data) = BitVec.ofNat 64 (remOf 16 bs.length) := by
      rw [remS, remSym (k := 4) (a := 15) (b := 16) (by decide) rfl rfl]; rw [show (pm.envAt k g st.data).vars 3 = g 3 from rfl, h3]
    have hremN : (BitVec.ofNat 64 (remOf 16 bs.length)).toNat = remOf 16 bs.length :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 21 + BitVec.ofNat 64 (8 * 0)) 128 :=
      hbuf'.2.2.1.sub (by omega) (by decide)
    refine .done _ (.inr (.inl ⟨_, hA.next (B := v16) hm hpc (σ := σP16) (p := 4) (lim := [])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => rfl) rfl (fun r hr => by interval_cases r <;> rfl) rfl rfl rfl hk0
        (j := 0) (L := 640) (o := 0) (by decide) (by omega) (by show some (g 4, 640) = _; rw [h4, ← hrsi0])
        (b := g 21 + BitVec.ofNat 64 (8 * 0)) (W := 128) (by decide) (congrArg (fun x => some (x, 128)) e23) hslot)
      (loop_aliases rfl rfl rfl (by show BinOp.apply .add .W64 (g 4) _ = _; rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64]; rfl) rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨0, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, rfl, by show g 4 = _; rw [h4, ← hrsi0],
        fun i _ h => absurd h (Nat.not_lt_zero _)⟩, rfl, ?_, ?_, ?_⟩⟩))
    · unfold remOf; split <;> omega
    · show (BinOp.apply .sub .W64 (g 3) ((remS 15 16).eval (pm.envAt k g st.data))).toNat = _
      rw [hrem, sub_toNat (by rw [hremN, h3]; omega), hremN, h3]
    · show ((remS 15 16).eval (pm.envAt k g st.data)).toNat = _
      rw [hrem, hremN]
  · -- the four-block loop
    have h17 : bs.length < 17 := by simpa [SBool.eval, Sym.eval, ult_iff, h3] using hc.1
    have h5 : ¬ bs.length < 5 := by simpa [SBool.eval, Sym.eval, ult_iff, h3] using hc.2.1
    have hbuf := hz hc.2.2.1 rfl
    obtain ⟨hbuf', hk0⟩ := hleaf hm (by decide +kernel) hbuf
    have hr := remOf_pos 4 bs.length (by decide)
    have hrem : (remS 3 4).eval (pm.envAt k g st.data) = BitVec.ofNat 64 (remOf 4 bs.length) := by
      rw [remS, remSym (k := 2) (a := 3) (b := 4) (by decide) rfl rfl]; rw [show (pm.envAt k g st.data).vars 3 = g 3 from rfl, h3]
    have hremN : (BitVec.ofNat 64 (remOf 4 bs.length)).toNat = remOf 4 bs.length :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 21 + BitVec.ofNat 64 (8 * 0)) 32 :=
      hbuf'.2.2.1.sub (by omega) (by decide)
    refine .done _ (.inr (.inr (.inl ⟨_, hA.next (B := v4) hm hpc (σ := σP4) (p := 4) (lim := [])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => rfl) rfl (fun r hr => by interval_cases r <;> rfl) rfl rfl rfl hk0
        (j := 0) (L := 160) (o := 0) (by decide) (by omega) (by show some (g 4, 160) = _; rw [h4, ← hrsi0])
        (b := g 21 + BitVec.ofNat 64 (8 * 0)) (W := 32) (by decide) (congrArg (fun x => some (x, 32)) e23) hslot)
      (loop_aliases rfl rfl rfl (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 144) (g 4) = _
        rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, BitVec.add_comm]; rfl) rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨0, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, rfl, by show g 4 = _; rw [h4, ← hrsi0],
        fun i _ h => absurd h (Nat.not_lt_zero _)⟩, rfl, ?_, ?_⟩⟩)))
    · unfold remOf; split <;> omega
    · show (BinOp.apply .sub .W64 (g 3) ((remS 3 4).eval (pm.envAt k g st.data))).toNat = _
      rw [hrem, sub_toNat (by rw [hremN, h3]; unfold remOf; split <;> omega), hremN, h3]
  · -- the scalar loop
    have h5 : bs.length < 5 := by simpa [SBool.eval, Sym.eval, ult_iff, h3] using hc.1
    have hbuf := hz hc.2.1 rfl
    obtain ⟨hbuf', hk0⟩ := hleaf hm (by decide +kernel) hbuf
    have hslot : NewBlk σ0 m0 σ1 st'.data (g 21 + BitVec.ofNat 64 (8 * 0)) 8 :=
      hbuf'.2.2.1.sub (by omega) (by decide)
    have e22 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 4) = reg m0 .rsi + BitVec.ofNat 64 (40 * 0 + 24) := by
      rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, BitVec.add_comm, h4]
    refine .done _ (.inr (.inr (.inr ⟨_, hA.next (B := v1) hm hpc (σ := σP1) (p := 4) (lim := [])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => rfl) rfl (fun r hr => by interval_cases r <;> rfl) rfl rfl rfl hk0
        (j := 0) (L := 8) (o := 24) (by decide) (by omega)
        (congrArg (fun x => some (x, 8)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * 0)) (W := 8) (by decide) (congrArg (fun x => some (x, 8)) e23) hslot)
      (loop_aliases rfl rfl rfl (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl) rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨0, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, rfl, by show _ = _; exact e22,
        fun i _ h => absurd h (Nat.not_lt_zero _)⟩, hnpos⟩⟩)))

end

end

end ProverAsm.Bus.X64.LeafLayout
