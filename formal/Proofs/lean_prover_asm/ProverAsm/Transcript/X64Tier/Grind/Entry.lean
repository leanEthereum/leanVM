module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.Grind.Cuts
public import ProverAsm.Transcript.X64Tier.Grind.Call
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s entry, to the zero nonce's join

The entry is at `Cuts.entry` (`entry_at`): the frame (`grind`'s 672 bytes and the return address, in
the stack above its outer part) and the state, apart from the outer memory (`Out`). The walk from
the entry (`wEntry`) reaches `join0`, directly or through the copy's `duplex` (`afterDup0`), with the
copy at the frame's offset 184 a state whose nonce's absorption is the state's (`Pj0`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDup0 := run code (jumpTable code) cuts afterDup0.i afterDup0.S

public section

/-! ## The facts -/

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The zero nonce absorbed into `s` (`absorb` with `DS_POW_NONCE`): the grind's template. -/
def nonced (s : Sponge) : Sponge := Id.run (absorb (m := Id) keccakF1600 s 0 dsPowNonce)

/-- At the entry: the state of the sponge (ghost 5, RDI), the direction flag clear. -/
def P0 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ d.df = false

/-- At `join0`: the state as at the entry, the copy (the frame's offset 184) a state of a sponge
whose nonce's absorption is the state's, with `p < 4` scalars waiting (ghost 30). -/
def Pj0 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P0 c g d ∧ (g 30).toNat < 4 ∧ ∃ s, FsAt d.dmem (g 17 + BitVec.ofNat 64 184) s ∧
    s.pending.length = (g 30).toNat ∧ nonced s = nonced c.sponge

/-! ## The copy -/

/-- **The state's copy**: a walk that wrote, at the frame's offset `184 + j`, byte `j % 8` of the
state's word at `8 (j / 8)` for each `j < 240`, leaves there a state of the sponge. -/
theorem fsAt_copy [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b0 : BitVec 64} (hb0 : env.regions[0]? = some (b0, 680)) {s : Sponge}
    (hfs : FsAt env.mem0 (env.base 1) s)
    (hfw : ∀ j < 240, findWrite 0 (184 + j) S.mem = some (.load 1 (8 * (j / 8)) 8, j % 8)) :
    FsAt d.dmem (b0 + BitVec.ofNat 64 184) s := by
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl : B.length = 240 := length_stateBytes hB
  refine ⟨B, hB, fun i hi => ?_⟩
  rw [addr_add, hm.mem 0 b0 680 hb0 (184 + i) (by omega), memByte, hfw i (by omega)]
  have h := byteOf_load_bytes (env := env) (r := 1) (o := 8 * (i / 8)) (t := i % 8) hat
    (Nat.mod_lt _ (by decide)) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i from Nat.div_add_mod i 8, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact congrArg some h

/-! ## The frame -/

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

omit [Kraken.Labels] he in
theorem n_ge (c : Call) : 672 ≤ c.n := by
  show 672 ≤ grindStack c.S
  unfold grindStack
  omega

theorem base_toNat : (rspOf c.m0 - BitVec.ofNat 64 672).toNat = (rspOf c.m0).toNat - 672 := by
  have := he.stack.1
  have := n_ge c
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem stk_toNat : c.stk.1.toNat = (rspOf c.m0).toNat - c.n := by
  have := he.stack.1
  show (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **The frame lies in the stack, above its outer part.** -/
theorem frame_in {q : BitVec 64} (h : InRange (rspOf c.m0 - BitVec.ofNat 64 672) 680 q) :
    InRange c.stk.1 c.stk.2 q ∧ ¬InRange c.stk.1 (c.n - 672) q := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn := n_ge c
  have hg := base_toNat he
  have hs := stk_toNat he
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  have hq : (rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 j).toNat =
      (rspOf c.m0).toNat - 672 + j := by
    rw [toNat_add_ofNat _ _ (by omega), hg]
  have hst : c.stk.2 = c.n + 8 := rfl
  unfold InRange
  rw [BitVec.toNat_sub, hq, hs, hst]
  constructor <;> omega

/-- The frame's bytes are mapped. -/
theorem frame_mapped : Mapped c.m0.dmem (rspOf c.m0 - BitVec.ofNat 64 672) 680 := fun i hi => by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn := n_ge c
  have hg := base_toNat he
  have hs := stk_toNat he
  have := he.stack.2.2 (c.n - 672 + i) (by omega)
  have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 672 + i) =
      rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', hg]
    omega
  rwa [e] at this

theorem frame_nw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 672) 680 := by
  have h2 := he.stack.2.1
  have hg := base_toNat he
  unfold NoWrap
  omega

/-- The frame is apart from the state. -/
theorem frame_ps : Apart (rspOf c.m0 - BitVec.ofNat 64 672) 680 c.ps psSize := by
  have ha := he.stk_ps
  have hg := base_toNat he
  have hs := stk_toNat he
  have hn := n_ge c
  have := he.stack.1
  have hst : c.stk.2 = c.n + 8 := rfl
  unfold Apart at *
  rw [hst, hs] at ha
  omega

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The entry, at `Cuts.entry`**. -/
theorem entry_at {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P (entryG c.m0 672 []) c.m0) :
    At2 k c.m0 672 (Out c) NoH entry P (entryG c.m0 672 []) ⟨c.m0, Host.addrOf k⟩ := by
  have hg17 : entryG c.m0 672 [] 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [entryG_low (by decide)]; rfl
  have hg5 : entryG c.m0 672 [] 5 = c.ps := by
    rw [entryG_low (by decide)]; exact fixedG_reg c.m0 672 .rdi
  have hwf : (entry.envAt k (entryG c.m0 672 []) c.m0).WFRo := by
    refine Env.wf_of_ro ?_ ?_
    · show AllOf _ [(entryG c.m0 672 [] 17, 680), (entryG c.m0 672 [] 5, 288)]
      rw [hg17, hg5]
      exact ⟨⟨frame_mapped he, frame_nw he⟩, ⟨he.psMap, he.ps_nw⟩, trivial⟩
    · intro r r' b b' n n' hro hne hb hb'
      have hL : (entry.envAt k (entryG c.m0 672 []) c.m0).regions =
          [(entryG c.m0 672 [] 17, 680), (entryG c.m0 672 [] 5, 288)] := rfl
      have hR : (entry.envAt k (entryG c.m0 672 []) c.m0).roRegions = [1] := rfl
      rw [hL] at hb hb'
      rw [hR] at hro
      match r, r', hb, hb' with
      | 0, 1, hb, hb' =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb hb'
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := hb'
        rw [hg17, hg5]
        exact frame_ps he
      | 1, _, _, _ => simp at hro
      | 0, 0, _, _ => exact absurd rfl hne
      | r + 2, _, hb, _ => simp at hb
      | 0, r' + 2, _, hb' => simp at hb'
  refine At2.entry2 (rest := [(Reg64.rdi.idx, 288)]) (labs := []) (lw := []) (ret := 36) (ro := [1])
    hwf (fun w hw => by cases hw) (fun r b n hr i hi => ?_) hP
  match r, hr with
  | 0, hr =>
    have : (some (entryG c.m0 672 [] 17, 680) : Option (BitVec 64 × Nat)) = some (b, n) := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hg17]
    have h := frame_in he (inRange_add _ hi)
    exact he.not_out (.inl h.1) h.2
  | 1, hr =>
    have : (some (entryG c.m0 672 [] 5, 288) : Option (BitVec 64 × Nat)) = some (b, n) := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hg5]
    have hin : InRange c.ps psSize (c.ps + BitVec.ofNat 64 i) := inRange_add _ hi
    refine he.not_out (.inr hin) fun hl => ?_
    obtain ⟨j, hj, e⟩ := InRange.exists (InRange.mono hl (show c.n - 672 ≤ c.stk.2 by
      show c.n - 672 ≤ c.n + 8; omega))
    exact not_inRange_of_apart he.stk_ps he.stk_nw he.ps_nw hj (e ▸ hin)
  | r + 2, hr => simp [Cut2.entry, Cut.entry, Cut.regions] at hr

/-- **From the entry to `join0`, fewer than four scalars waiting**: the ground is empty, so no panic,
and the copy is the state's. (With four, the copy's `duplex` comes first: not yet proved.) -/
theorem entry_join_lt (hp : Placed code k) (h4 : c.sponge.pending.length ≠ 4) {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) NoH join0 (Pj0 c) g st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨c.m0, Host.addrOf k⟩ := by
  have hg5 : entryG c.m0 672 [] 5 = c.ps := by
    rw [entryG_low (by decide)]; exact fixedG_reg c.m0 672 .rdi
  have hA : At2 k c.m0 672 (Out c) NoH entry (P0 c) (entryG c.m0 672 []) ⟨c.m0, Host.addrOf k⟩ :=
    entry_at he ⟨by rw [hg5]; exact he.fs, he.df⟩
  have hfsE : FsAt (entry.envAt k (entryG c.m0 672 []) c.m0).mem0
      ((entry.envAt k (entryG c.m0 672 []) c.m0).base 1) c.sponge := by
    show FsAt c.m0.dmem (entryG c.m0 672 [] 5) c.sponge
    rw [hg5]; exact he.fs
  have htag := load_tag hfsE he.ground
  have hcount := load_count hfsE
  refine At2.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- The ground taken: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join0`, the copy the state's.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, hcount] at hc
    have h4 := FsAt.count_le he.fs
    have hlt : c.sponge.pending.length < 4 := by
      rcases Nat.lt_or_ge c.sponge.pending.length 4 with h | h
      · exact h
      · exfalso
        have h' : c.sponge.pending.length = 4 := by omega
        rw [h'] at hc
        exact absurd hc (by decide)
    have hcN : (BitVec.ofNat 64 c.sponge.pending.length).toNat = c.sponge.pending.length := by
      rw [BitVec.toNat_ofNat]; omega
    have hsame := hm.sameOutside_within hA.wf (lim := [(0, 0, 672)]) (by decide +kernel)
    refine kJ _ _ (hA.next (B := join0) hm hpc (σ := [(30, .load 1 232 8)]) (p := 2)
      (lim := [(0, 0, 672)]) (by decide +kernel) (fresh2_none (by decide : join0.rs.length ≤ 2))
      (fun q hq => by cases hq) (fun q hq => ?_)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      ⟨⟨?_, hm.df.trans he.df⟩, ?_, c.sponge, ?_, ?_, rfl⟩)
    · simp only [join0, List.mem_singleton] at hq
      subst hq
      show ((entry.envAt k (entryG c.m0 672 []) c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]; exact hlt
    · show FsAt st'.data.dmem (entryG c.m0 672 [] 5) c.sponge
      rw [hg5]
      refine FsAt.keep he.fs hsame fun i hj => ?_
      have := not_inLim hA.wf (r' := 1) (hi := 240) (lim := [(0, 0, 672)]) rfl (by decide)
        (by decide +kernel) (Nat.zero_le _) hj
      have e : entryG c.m0 672 [] (Reg64.rdi.idx, 288).1 = c.ps := hg5
      rw [e] at this
      exact this
    · show ((entry.envAt k (entryG c.m0 672 []) c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]; exact hlt
    · exact fsAt_copy hm rfl hfsE (by decide +kernel)
    · show _ = ((entry.envAt k (entryG c.m0 672 []) c.m0).load 1 232 8).toNat
      rw [hcount, hcN]
  · -- Four scalars wait: excluded.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, hcount] at hc
    have hlt : c.sponge.pending.length < 2 ^ 64 := by have := FsAt.count_le he.fs; omega
    have e := hc.1
    simp only [Bool.not_eq_false', beq_iff_eq] at e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact h4 this

end

end

end ProverAsm.Transcript.X64Tier.Grind
