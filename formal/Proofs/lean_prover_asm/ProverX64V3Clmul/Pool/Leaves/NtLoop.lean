module

public import ProverX64V3Clmul.Pool.Leaves.LoopWalks
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# `build_leaves`' trampoline: a stream copy's loop of non-temporal stores

A stream copy's middle (an `NtLoop` whose template and walk are `NtLoop.Ok` and `NtLoop.Walk`):
from the destination's 64-byte aligned address `A`, the source `Sv`, the offset `c` and the bound
`B`, each iteration copies the 64 bytes at `Sv + c` to `A + c` and adds 64 to `c` while it is
below `B`.

- `NtHead L A Sv B c d`: the machine state at the loop's head;
- `nt_iter`: one iteration, as `ntLoop` (`ProverAsm.Witness.X64.Tramp.Stream`) asks;
- `ntLoop_spec`: from the head at `0`, the loop's exit with the `B` bytes at `A` those at `Sv`,
  memory written only there, the registers but the offset's and those it overwrites kept.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of align_bound)
open ProverAsm.Witness.X64.Tramp (Copied ntLoop add_ofNat_add toNat_add_ofNat_of)

@[expose] public section

/-- The loop's ghosts at offset `c`: the destination (70), the offset (71), the source past 32 (72),
the destination past 32 (73), the bound (61). -/
def ntVars (A Sv : BitVec 64) (B c : Nat) (j : Nat) : BitVec 64 :=
  if j = 70 then A else if j = 71 then BitVec.ofNat 64 c else if j = 72 then Sv + 32#64
  else if j = 73 then A + 32#64 else if j = 61 then BitVec.ofNat 64 B else 0

/-- The loop's regions at offset `c`: the destination's and the source's 64 bytes. -/
def ntRegions (A Sv : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) :=
  [(A + BitVec.ofNat 64 c, 64), (Sv + BitVec.ofNat 64 c, 64)]

/-- The loop's environment. -/
def ntEnv [Kraken.Labels] (L : NtLoop) (d : MachineData) (A Sv : BitVec 64) (B c : Nat) : Env :=
  L.T.env d (ntRegions A Sv c) (ntVars A Sv B c)

/-- **The loop's head** at offset `c`: the registers the ghosts; the destination's and the source's
`B` bytes mapped. -/
structure NtHead (L : NtLoop) (A Sv : BitVec 64) (B c : Nat) (d : MachineData) : Prop where
  regs : ∀ p ∈ L.T.regs, ∀ j, p.2 = .var j → d.regs.get64 p.1 = ntVars A Sv B c j
  cmod : c % 64 = 0
  dst : Mapped d.dmem A B
  src : Mapped d.dmem Sv B

/-- What an iteration keeps: the registers but the offset's and those it overwrites, and the
direction flag. -/
def NtKeep (L : NtLoop) (d d' : MachineData) : Prop :=
  (∀ r, r ≠ L.cr → r ≠ L.clob → d'.regs.get64 r = d.regs.get64 r) ∧ d'.df = d.df

/-- The loop's facts that no iteration changes: `A` 64-aligned, `B` a multiple of 64, the two
ranges not wrapping and apart. -/
structure NtOk (A Sv : BitVec 64) (B : Nat) : Prop where
  Aal : A.toNat % 64 = 0
  Bmod : B % 64 = 0
  dstNoWrap : NoWrap A B
  srcNoWrap : NoWrap Sv B
  apart : Apart A B Sv B
  Blt : B < 2 ^ 64

end

public section

theorem NtKeep.trans {L : NtLoop} {a b c : MachineData} (h1 : NtKeep L a b) (h2 : NtKeep L b c) :
    NtKeep L a c :=
  ⟨fun r h h' ↦ (h2.1 r h h').trans (h1.1 r h h'), h2.2.trans h1.2⟩

theorem toNat_addc {x : BitVec 64} {B c : Nat} (hx : NoWrap x B) (hc : c + 64 ≤ B) :
    (x + BitVec.ofNat 64 c).toNat = x.toNat + c :=
  toNat_add_ofNat_of (by unfold NoWrap at hx; omega)

section
variable [Kraken.Labels] {L : NtLoop} {A Sv : BitVec 64} {B c : Nat} {d : MachineData}

theorem nt_wf (hL : L.Ok) (hl : NtOk A Sv B) (h : NtHead L A Sv B c d) (hc : c + 64 ≤ B) :
    (ntEnv L d A Sv B c).WFRo := by
  obtain ⟨-, hro, -⟩ := hL
  have hdw := hl.dstNoWrap
  have hsw := hl.srcNoWrap
  have hap := hl.apart
  have e1 := toNat_addc hdw hc
  have e2 := toNat_addc hsw hc
  unfold NoWrap at hdw hsw
  unfold Apart at hap
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hr hne hb hb' ↦ ?_)
  · simp only [ntRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨fun i hi ↦ by rw [add_ofNat_add]; exact h.dst _ (by omega),
        show (A + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ by rw [add_ofNat_add]; exact h.src _ (by omega),
        show (Sv + BitVec.ofNat 64 c).toNat + 64 ≤ 2 ^ 64 by omega⟩
  · have hr0 : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by rw [hro]; exact List.mem_singleton_self 1) hr
      · simp [ntRegions] at hb
    subst hr0
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [ntRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · simp [ntRegions] at hb'

/-- Each alias a loop's template may have holds. -/
theorem nt_alias {a : Sym × Nat × Int} (ha : a ∈ ntAliases) :
    a.1.eval (ntEnv L d A Sv B c) = (ntEnv L d A Sv B c).base a.2.1 + BitVec.ofInt 64 a.2.2 := by
  have h32 : BitVec.ofInt 64 32 = 32#64 := rfl
  have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [ntAliases, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · show BitVec.ofNat 64 c + A = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
    rw [h0]; bv_omega
  · show A + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 0
    rw [h0]; bv_omega
  · show 32#64 + (BitVec.ofNat 64 c + A) = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
    rw [h32]; bv_omega
  · show (A + 32#64) + BitVec.ofNat 64 c = (A + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
    rw [h32]; bv_omega
  · show (Sv + 32#64) + BitVec.ofNat 64 c = (Sv + BitVec.ofNat 64 c) + BitVec.ofInt 64 32
    rw [h32]; bv_omega

theorem nt_match (hL : L.Ok) (hl : NtOk A Sv B) (h : NtHead L A Sv B c d) :
    Match (ntEnv L d A Sv B c) L.T.S d := by
  obtain ⟨hsz, -, hbd, hlab, hkn, hvr, hal, hrg, -⟩ := hL
  have hal32 : (A + BitVec.ofNat 64 c).toNat % 32 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 64)]
    have := hl.Aal; have := h.cmod; omega
  refine Tpl.match_of (by rw [hsz]; simp [RegionsOk, ntRegions]) (fun p hp ↦ ?_)
    (fun p hp ↦ by rw [List.isEmpty_iff.mp hlab] at hp; cases hp) (fun p hp ↦ ?_)
    (fun p hp ↦ nt_alias (hal p hp)) (fun w hw ↦ by rw [List.isEmpty_iff.mp hkn] at hw; cases hw)
    (fun p hp ↦ by rw [List.isEmpty_iff.mp hvr] at hp; cases hp)
  · obtain ⟨hv, -⟩ := hrg p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | hv | hv | hv | hv <;> rw [hv] <;> exact h.regs p hp _ hv
  · rw [hbd, List.mem_singleton] at hp
    subst hp
    exact align_bound (r := 0) (k := 5) (by decide) hal32

theorem nt_cond (hB : B < 2 ^ 64) (hc : c + 64 ≤ B) :
    ntCond.eval (ntEnv L d A Sv B c) = decide (c + 64 < B) := by
  have h71 : (ntEnv L d A Sv B c).vars 71 = BitVec.ofNat 64 c := rfl
  have h61 : (ntEnv L d A Sv B c).vars 61 = BitVec.ofNat 64 B := rfl
  simp only [ntCond, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, h71, h61, low_W64, ext_W64]
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_decide,
    show Width.W64.bits = 64 from rfl]
  omega

/-- **An iteration's bytes**: the destination chunk is the source chunk. -/
theorem nt_bytes (hL : L.Ok) (hl : NtOk A Sv B) (h : NtHead L A Sv B c d) (hc : c + 64 ≤ B)
    {d' : MachineData} (hm : Match (ntEnv L d A Sv B c) L.S0 d') :
    Copied d.dmem d'.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hby, -⟩ := hL
  intro i hi
  rw [hm.mem 0 (A + BitVec.ofNat 64 c) 64 rfl i hi]
  unfold memByte
  rw [hby i hi]
  simp only
  rw [show (Sym.load 1 (8 * (i / 8)) 8).eval (ntEnv L d A Sv B c) =
    (ntEnv L d A Sv B c).load 1 (8 * (i / 8)) 8 from rfl, byteOf_load (by omega) (by decide)]
  rw [show 8 * (i / 8) + i % 8 = i by omega]
  have hmap : (d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i)).isSome := by
    rw [add_ofNat_add]; exact h.src _ (by have := hl.srcNoWrap; omega)
  show some (((d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i))).getD 0) = _
  revert hmap
  cases d.dmem.get? (Sv + BitVec.ofNat 64 c + BitVec.ofNat 64 i) <;> simp

/-- **An iteration writes only its destination chunk.** -/
theorem nt_same (hL : L.Ok) (hl : NtOk A Sv B) (h : NtHead L A Sv B c d) (hc : c + 64 ≤ B)
    {d' : MachineData} (hm : Match (ntEnv L d A Sv B c) L.S0 d') :
    SameOutside d.dmem d'.dmem (InRange (A + BitVec.ofNat 64 c) 64) := by
  have hwi := hL.2.2.2.2.2.2.2.2.2.2.2.2
  refine ((hm.sameOutside_within (nt_wf hL hl h hc) hwi).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_)
  simp only [List.mem_singleton] at hp
  subst hp
  have hb' : (A + BitVec.ofNat 64 c, 64) = (b, sz) := Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  simp only at h1 h2
  have := hl.dstNoWrap
  have := toNat_addc hl.dstNoWrap hc
  unfold NoWrap at *
  rw [inRange_iff (by omega)]
  omega

/-- **An iteration keeps the registers but the offset's and those it overwrites.** -/
theorem nt_regs (hL : L.Ok) (hl : NtOk A Sv B) (h : NtHead L A Sv B c d) {d' : MachineData}
    (hm : Match (ntEnv L d A Sv B c) L.S0 d') {r : Reg64} (h1 : r ≠ L.cr) (h2 : r ≠ L.clob) :
    d'.regs.get64 r = d.regs.get64 r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hkp, hsm, -⟩ := id hL
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsm r (mem_allRegs r))
  have hk : L.S0.reg r = L.T.S.reg r := by
    rcases hkp r (mem_allRegs r) with e | e | e
    · exact absurd e h1
    · exact absurd e h2
    · exact e
  exact (nt_match hL hl h).reg_eq hm hv (hk.trans hv)

/-- **The head at the next offset**: the offset's register advanced by 64, the others kept. -/
theorem nt_next (hL : L.Ok) (hl : NtOk A Sv B) (h : NtHead L A Sv B c d) {d' : MachineData}
    (hm : Match (ntEnv L d A Sv B c) L.S0 d') (hk : Kept d.dmem d'.dmem) :
    NtHead L A Sv B (c + 64) d' := by
  obtain ⟨-, -, -, -, -, -, -, hrg, hcr, -⟩ := id hL
  refine ⟨fun p hp j hj ↦ ?_, by have := h.cmod; omega, h.dst.of_kept hk, h.src.of_kept hk⟩
  obtain ⟨-, hiff, hcl⟩ := hrg p hp
  by_cases hpc : p.1 = L.cr
  · have hj71 : j = 71 := by have := hiff.mp hpc; rw [hj] at this; cases this; rfl
    subst hj71
    rw [hpc, hm.regs _ _ hcr]
    show BitVec.ofNat 64 64 + BitVec.ofNat 64 c = BitVec.ofNat 64 (c + 64)
    rw [← BitVec.ofNat_add, Nat.add_comm]
  · have hj71 : j ≠ 71 := fun e ↦ hpc (hiff.mpr (e ▸ hj))
    rw [nt_regs hL hl h hm hpc (hcl.resolve_left hpc), h.regs p hp j hj]
    unfold ntVars
    simp only [hj71, ↓reduceIte]

end

section
variable [Host] {k : Nat} {L : NtLoop} {A Sv : BitVec 64} {B : Nat}

/-- **An iteration**: from the head at `c`, the chunk at `c` copied, then the head at `c + 64` or
the exit. -/
theorem nt_iter (hp : Placed code k) (hL : L.Ok) (hw : L.Walk) (hl : NtOk A Sv B) (c : Nat)
    (d : MachineData) (hc : c + 64 ≤ B) (h : NtHead L A Sv B c d) :
    Eventually (step1 Host.exe) (fun st ↦
      Copied d.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside d.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept d.dmem st.data.dmem ∧ NtKeep L d st.data ∧
      (c + 64 < B → st.pc = Host.addrOf (k + L.head) ∧ NtHead L A Sv B (c + 64) st.data) ∧
      (B ≤ c + 64 → st.pc = Host.addrOf (k + L.out))) ⟨d, Host.addrOf (k + L.head)⟩ := by
  have hwf := nt_wf hL hl h hc
  have hcond := nt_cond (L := L) (d := d) (A := A) (Sv := Sv) hl.Blt hc
  have done : ∀ st : MachineState, Match (ntEnv L d A Sv B c) L.S0 st.data →
      Copied d.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside d.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept d.dmem st.data.dmem ∧ NtKeep L d st.data := fun st hm ↦
    ⟨nt_bytes hL hl h hc hm, nt_same hL hl h hc hm, hm.kept_ro hwf,
      fun r h1 h2 ↦ nt_regs hL hl h hm h1 h2, hm.df⟩
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (nt_match hL hl h)
    ⟨fun st ⟨hm, hc', hpc⟩ ↦ ?_, fun st ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hlt : c + 64 < B := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    exact .done _ ⟨h1, h2, h3, h4, fun _ ↦ ⟨hpc, nt_next hL hl h hm h3⟩, fun h' ↦ absurd hlt (by omega)⟩
  · have hge : B ≤ c + 64 := by
      have := hc'.1
      simp only at this
      rw [hcond] at this
      simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := done st hm
    exact .done _ ⟨h1, h2, h3, h4, fun h' ↦ absurd hge (by omega), fun _ ↦ hpc⟩

/-- **A stream copy's loop**: from its head at `0` with `B > 0`, the machine reaches its exit with
the `B` bytes at `A` those at `Sv`, memory written only there, the registers but the offset's and
those an iteration overwrites kept. -/
theorem ntLoop_spec (hp : Placed code k) (hL : L.Ok) (hw : L.Walk) (hl : NtOk A Sv B) (hB : 0 < B)
    {d : MachineData} (h : NtHead L A Sv B 0 d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + L.out) ∧
      Copied d.dmem st.data.dmem A Sv B ∧ SameOutside d.dmem st.data.dmem (InRange A B) ∧
      Kept d.dmem st.data.dmem ∧ NtKeep L d st.data) ⟨d, Host.addrOf (k + L.head)⟩ := by
  have := ntLoop (head := Host.addrOf (k + L.head)) (out := Host.addrOf (k + L.out))
    (NtHead L A Sv B) (NtKeep L) NtKeep.trans hl.dstNoWrap hl.srcNoWrap hl.apart (nt_iter hp hL hw hl)
    (B / 64 - 1) (c := 0) (by have := hl.Bmod; omega) h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, Nat.sub_zero] at this
  exact this

end

end

end ProverX64V3Clmul.Pool.Leaves
