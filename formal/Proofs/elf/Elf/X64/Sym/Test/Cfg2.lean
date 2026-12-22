module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcVmX64.Code.Vm.KinvSq
public meta import Bridge.NativeRustcVmX64.Code.Vm.KinvSq
public import Bridge.NativeRustcVmX64.Code.Vm.FieldKsquare

/-!
# A cut proof of a loop that calls: `kinv::sq` of the pinned leanVM verifier

`kinv2sq(x, n)` of the pinned x86-64 assembly (`vm-x86_64.s`): `n` calls of `ksquare` in a loop,
saving RBX (the count, in EBX) in a 16-byte frame. Given `ksquare`'s contract (an abstract
function `sq` of RDI in RAX, the callee-saved registers and mapped bytes kept, memory outside
the 64 bytes below its RSP as it was) and a nonzero `n`, it returns `sq` applied `n` times to `x`.

The cuts: the entry (`Cut2.entry`: the 24-byte frame, region 0), the loop head (directive 5, RAX
the value after `i` squarings, RBX the count left) and the cut after the call (directive 8). The
frame's pushed word and the call's return slot are the dirty range `[0, 16)` of region 0; the
callee's footprint is the 64 bytes below the frame (`Out`, outer memory).

- `wEntry`, `wHead`, `wPost`: the walks, their leaves checked by the kernel;
- `head_call`: at the head, the call (`At2.call`) reaches the cut after it;
- `post_step`: after the call, the head again with a smaller count (by the fast check,
  `At2.nextF`), or the exit;
- `kinv2sq_spec`: from the entry (`At2.entry2`, `At2.next`, `Cfg.spec2`).
-/

namespace NativeRustcX64.Sym.Cfg.Test.KinvSq

open NativeRustcVmX64.Vm.KinvSq

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

/-- The entry: the 16-byte frame and its return address (region 0). -/
def entry : Cut2 := Cut2.entry 16 [] [] []

/-- The callee-saved registers besides RBX, as at the entry. -/
def keep : List (Reg64 × Sym) := [.rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- The loop head: RAX ghost 18, RBX ghost 19, RBX pushed at frame offset 8; the walk's call
returns to directive 8. -/
def head : Cut2 where
  i := 5
  rs := [(17, 24)]
  regs := ([(.rsp, .ptr 0 8), (.rax, .var 18), (.rbx, .var 19)] : List (Reg64 × Sym)) ++ keep
  words := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var 1⟩]
  dirty := [(0, 0, 16)]
  ret := 8

/-- After the call: RAX is the callee's result, ghost 20. -/
def post : Cut2 where
  i := 8
  rs := [(17, 24)]
  regs := ([(.rsp, .ptr 0 8), (.rax, .var 20), (.rbx, .var 19)] : List (Reg64 × Sym)) ++ keep
  words := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var 1⟩]
  dirty := [(0, 0, 16)]

/-- The cuts, by index. -/
def node : Nat → Cut2
  | 0 => head
  | _ => post

sym_walk wEntry := run code (jumpTable code) [5] entry.i entry.S

sym_walk wHead := run code (jumpTable code) [5] head.i head.S

sym_walk wPost := run code (jumpTable code) [5] post.i post.S

/-! ## The facts -/

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The squaring `n` times. -/
def iter (sq : BitVec 64 → BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, x => x
  | i + 1, x => sq (iter sq i x)

/-- The count, EDI's low 32 bits... ESI's: the loop runs `n` times. -/
def cnt (m0 : MachineData) : Nat := (m0.regs.get64 .rsi).toNat % 2 ^ 32

/-- The callee's footprint, outer memory: the 64 bytes below the frame. -/
def Out (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 64) 64 a

/-- At the entry: the loop runs. -/
def Pe (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop := fun _ _ => cnt m0 ≠ 0

/-- At the head, after `i` squarings: ghost 19 the count left, ghost 18 the value. -/
def Ph (sq : BitVec 64 → BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => (g 19).toNat < 2 ^ 32 ∧ ∃ i, i < cnt m0 ∧ (g 19).toNat = cnt m0 - i ∧
    g 18 = iter sq i (m0.regs.get64 .rdi)

/-- After the `(i+1)`th call: ghost 20 the value. -/
def Pc (sq : BitVec 64 → BitVec 64) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => (g 19).toNat < 2 ^ 32 ∧ ∃ i, i < cnt m0 ∧ (g 19).toNat = cnt m0 - i ∧
    g 20 = iter sq (i + 1) (m0.regs.get64 .rdi)

/-- The facts at each cut. -/
def fact (sq : BitVec 64 → BitVec 64) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Ph sq m0
  | _ => Pc sq m0

/-- The measure: twice the count left, one more at the head. -/
def μ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 2 * (g 19).toNat + 1
  | _, g, _ => 2 * (g 19).toNat

section
variable [Host]

/-- `ksquare`'s contract: RAX the square of RDI (abstractly, `sq`), the callee-saved registers and
mapped bytes kept, memory outside the 64 bytes below RSP as it was. -/
def KPost (sq : BitVec 64 → BitVec 64) (m m' : MachineData) : Prop :=
  Saved m m' ∧ SameOutside m.dmem m'.dmem (InRange (rspOf m - BitVec.ofNat 64 64) 64) ∧
    m'.regs.get64 .rax = sq (m.regs.get64 .rdi)

omit [Host] in
/-- The window below the frame does not meet the frame. -/
theorem not_win {b : BitVec 64} (hb : 64 ≤ b.toNat) {i : Nat} (hi : i < 2 ^ 32) :
    ¬InRange (b - BitVec.ofNat 64 64) 64 (b + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

/-- The ksquare callee. -/
abbrev ksq : Label := NativeRustcVmX64.Vm.FieldKsquare.entryLabel

variable {k : Nat} {m0 : MachineData} {sq : BitVec 64 → BitVec 64}

/-- **The call**: from the head, `ksquare`'s contract reaches the cut after the call, the count as
it was. -/
theorem head_call (hp : Placed code k) (hspec : Spec (Kraken.Labels.label! ksq) (fun _ => True) (KPost sq))
    (hlow : 80 ≤ (rspOf m0).toNat) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out m0) NoH head (Ph sq m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 16 (Out m0) NoH post (Pc sq m0) g' st' ∧
      g' 19 = g 19) st := by
  refine At2.walk hp hA (cuts := [5]) (jt := jumpTable code) wHead ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hb17 : g 17 + BitVec.ofNat 64 16 = rspOf m0 := hA.fixed.base
  have hrsp : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (head.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := head.envAt k g st.data) (b := g 17) (n := 24) rfl]
    show g 17 + 0#64 = _
    rw [BitVec.add_zero]
  have hrdi : st1.data.regs.get64 .rdi = g 18 := hm.regs .rdi (.var 18) rfl
  refine Eventually.mono (At2.call hA hm hpc hspec trivial rfl (σ := []) (res := [(.rax, 20)])
    (resM := []) (p := 1) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := InRange (rspOf st1.data - BitVec.ofNat 64 64) 64) (by decide +kernel) ?_)
    fun st2 h => ⟨_, h, rfl⟩
  intro st2 ⟨hsv, hso, hrax⟩
  refine ⟨⟨hso.mono fun a h => .inr (.inl h), fun a h => ?_, fun r b n hr i hi h => ?_, hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 1),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  · refine .inl ?_
    unfold Out
    rw [hrsp] at h
    have : g 17 = rspOf m0 - BitVec.ofNat 64 16 := by rw [← hb17]; bv_omega
    rw [this] at h
    exact h
  · have hr' : b = g 17 ∧ n = 24 := by
      rcases r with _ | r
      · have : (some (g 17, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hr
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact ⟨this.1.symm, this.2.symm⟩
      · exact absurd hr (by simp [Cut.envAt, Cut.env, Cut.regions, head, Env.ofMachine])
    obtain ⟨rfl, rfl⟩ := hr'
    rw [hrsp] at h
    exact not_win (by bv_omega) (by omega) h
  · obtain ⟨hlt, i, hi, h19', h18⟩ := hA.p
    refine ⟨hlt, i, hi, h19', ?_⟩
    show st2.data.regs.get64 .rax = _
    rw [hrax, hrdi, h18]
    rfl

/-- The exit: the return address, RSP past it, the callee-saved registers and mapped bytes kept,
memory as it was but the frame's 16 bytes, the window below and what was not data memory, RAX the
value after the `n` squarings. -/
def Done (sq : BitVec 64 → BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem
      (fun a => InRange (rspOf m0 - BitVec.ofNat 64 16) 16 a ∨ Out m0 a ∨ Unm m0 a) ∧
    st.data.regs.get64 .rax = iter sq (cnt m0) (m0.regs.get64 .rdi)

/-- The dirty range is the frame's 16 bytes. -/
theorem dirty_inrange {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 16 (Out m0) NoH post P g st) {a : BitVec 64}
    (h : InLim (post.envAt k g st.data) (post.dirty ++ []) a) :
    InRange (rspOf m0 - BitVec.ofNat 64 16) 16 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' : q = (0, 0, 16) := by simpa [post] using hq
  subst hq'
  have hb' : b = g 17 := by
    have : (some (g 17, 24) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.1.symm
  subst hb'
  have hb17 : g 17 + BitVec.ofNat 64 16 = rspOf m0 := hA.fixed.base
  have hnw := hA.wf.noWrap 0 (g 17) 24 rfl
  have hg : rspOf m0 - BitVec.ofNat 64 16 = g 17 := by rw [← hb17]; bv_omega
  rw [hg, inRange_iff (by omega)]
  simp only at h1 h2
  omega

omit [Host] in
/-- The count after a squaring: `c - 1` in 32 bits. -/
theorem count_sub {c : BitVec 64} (h1 : 1 ≤ c.toNat) (h2 : c.toNat < 2 ^ 32) :
    (ext .W32 (low .W32 c - low .W32 1#64)).toNat = c.toNat - 1 := by
  simp [ext, low, Width.bits]
  omega

omit [Host] in
/-- The count after a squaring is zero when the count was one. -/
theorem count_zero {c : BitVec 64} (h2 : c.toNat < 2 ^ 32) :
    low .W32 (ext .W32 (low .W32 c - low .W32 1#64)) = low .W32 (0#64) ↔ c.toNat = 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [ext, low, Width.bits] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [ext, low, Width.bits]
    omega

/-- The ghosts after the call: RAX's result, the count less one. -/
def σ2 : List (Nat × Sym) := [(18, .var 20), (19, .bin .sub .W32 (.var 19) (.lit 1))]

/-- **After the call**: the head again with a smaller count, or the exit. -/
theorem post_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out m0) NoH post (Pc sq m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done sq m0 st' ∨ ∃ g',
      At2 k m0 16 (Out m0) NoH head (Ph sq m0) g' st' ∧ (g' 19).toNat < (g 19).toNat) st := by
  obtain ⟨hlt, i, hi, h19, h20⟩ := hA.p
  refine At2.walk hp hA (cuts := [5]) (jt := jumpTable code) wPost ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hc1 : (!(low .W32 (ext .W32 (low .W32 (g 19) - low .W32 1#64)) ==
        low .W32 (0#64))) = true := hc.1
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc1
    have hc19 : 1 ≤ (g 19).toNat := by omega
    have hne : (g 19).toNat ≠ 1 := fun h0 => hc1 ((count_zero hlt).mpr h0)
    have hE : gOf σ2 (post.envAt k g st.data) 19 = ext .W32 (low .W32 (g 19) - low .W32 1#64) := by
      simp [σ2, gOf, sv]
      rfl
    have hEn : (ext .W32 (low .W32 (g 19) - low .W32 1#64)).toNat = (g 19).toNat - 1 :=
      count_sub hc19 hlt
    -- The fast check (`edgeOkF`, `At2.nextF`).
    have hnext := hA.nextF (B := head) hm hpc (σ := σ2) (k0 := 18) (p := 1) (lim := [])
      (by decide +kernel) (fresh2_none (by decide : head.rs.length ≤ 1)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) (h.elim id False.elim)))
      (H' := NoH) (P' := Ph sq m0) ⟨by rw [hE, hEn]; omega, i + 1, by omega, by rw [hE, hEn]; omega, h20⟩
    exact .done _ (.inr ⟨_, hnext, by rw [hE, hEn]; omega⟩)
  · intro st' ⟨hm, hc, hpc⟩
    have hc1 : (!(low .W32 (ext .W32 (low .W32 (g 19) - low .W32 1#64)) ==
        low .W32 (0#64))) = false := hc.1
    simp only [Bool.not_eq_false', beq_iff_eq] at hc1
    have hc0 : (g 19).toNat = 1 := (count_zero hlt).mp hc1
    obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    refine .done _ (.inl ⟨h1, h2, h3, h4.mono fun q h => ?_, ?_⟩)
    · exact h.elim (fun h => .inl (dirty_inrange hA h)) fun h => h.elim False.elim .inr
    · rw [hm.regs .rax (.var 20) rfl]
      show g 20 = _
      rw [h20, show cnt m0 = i + 1 by omega]

/-- The ghosts at the head from the entry: RAX is RDI, RBX the low 32 bits of RSI. -/
def σ0 : List (Nat × Sym) := [(18, .var 5), (19, .un .trunc .W32 (.var 4))]

/-- **`kinv::sq`**: given `ksquare`'s contract, from the entry with a nonzero count and a stack that
does not wrap, the machine reaches the exit, RAX the value after `n` squarings. -/
theorem kinv2sq_spec (hp : Placed code k)
    (hspec : Spec (Kraken.Labels.label! ksq) (fun _ => True) (KPost sq))
    (hlow : 80 ≤ (rspOf m0).toNat) (hn : cnt m0 ≠ 0)
    (hwf : (entry.envAt k (entryG m0 16 []) m0).WFRo) :
    Eventually (step1 Host.exe) (Done sq m0) ⟨m0, Host.addrOf k⟩ := by
  have hlowg : ∀ j < 18, entryG m0 16 [] j = fixedG m0 16 j := fun j hj => entryG_low hj
  have hg17 : entryG m0 16 [] 17 = rspOf m0 - BitVec.ofNat 64 16 := by
    rw [hlowg 17 (by decide)]
    rfl
  have hA := At2.entry2 (Out := Out m0) (H := NoH) (P := Pe m0) (rest := []) (labs := []) (lw := []) (ret := 0)
    hwf (fun w hw => by cases hw) (fun r b n hr i hi => by
      have hr' : b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24 := by
        rcases r with _ | r
        · have : (some (entryG m0 16 [] 17, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hr
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          exact ⟨hg17 ▸ this.1.symm, this.2.symm⟩
        · exact absurd hr (by simp [Cut2.entry, Cut.entry, Cut.regions])
      obtain ⟨rfl, rfl⟩ := hr'
      exact not_win (by bv_omega) (by omega)) hn
  refine At2.walk hp hA (cuts := [5]) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  have hE : gOf σ0 (entry.envAt k (entryG m0 16 []) m0) 19 =
      ext .W32 (low .W32 (m0.regs.get64 .rsi)) := by
    show UnOp.apply .trunc .W32 (entryG m0 16 [] 4) = _
    rw [hlowg 4 (by decide), show fixedG m0 16 4 = m0.regs.get64 .rsi from fixedG_reg m0 16 .rsi]
    rfl
  have hEn : (ext .W32 (low .W32 (m0.regs.get64 .rsi))).toNat = cnt m0 := by
    simp [ext, low, cnt, Width.bits]
    omega
  have hnext := hA.next (B := head) hm hpc (σ := σ0) (p := 1) (lim := [(0, 8, 16)])
    (by decide +kernel) (fresh2_none (by decide : head.rs.length ≤ 1)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) (h.elim id False.elim)))
    (H' := NoH) (P' := Ph sq m0) ⟨by
        show (gOf σ0 (entry.envAt k (entryG m0 16 []) m0) 19).toNat < 2 ^ 32
        rw [hE, hEn]
        exact Nat.mod_lt _ (by decide), 0, Nat.pos_of_ne_zero hn, by
        show (gOf σ0 (entry.envAt k (entryG m0 16 []) m0) 19).toNat = cnt m0 - 0
        rw [hE, hEn]
        rfl, by
        show entryG m0 16 [] 5 = _
        rw [hlowg 5 (by decide), show fixedG m0 16 5 = m0.regs.get64 .rdi from fixedG_reg m0 16 .rdi]
        rfl⟩
  exact Cfg.spec2 node (fun _ => NoH) (fact sq m0) μ (j := 0) (fun j g st h => by
    rcases j with _ | j
    · exact Eventually.mono (head_call hp hspec hlow h) fun st' ⟨g', hA', h19⟩ =>
        .inr ⟨1, g', hA', by simp only [μ]; rw [h19]; omega⟩
    · exact Eventually.mono (post_step hp h) fun st' h' => h'.imp id fun ⟨g', hA', hlt⟩ =>
        ⟨0, g', hA', by simp only [μ]; omega⟩) hnext

end

/-- info: 'NativeRustcX64.Sym.Cfg.Test.KinvSq.kinv2sq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kinv2sq_spec

end

end NativeRustcX64.Sym.Cfg.Test.KinvSq
