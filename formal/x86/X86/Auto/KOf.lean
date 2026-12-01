module

public import X86.Auto.KOfWalks
public import X86.Auto.CarveOff
public import X86.Auto.BytesOpKit
public import X86.Pilot.ExecScalarsDec
public meta import X86.Auto.KOfWalks
public meta import X86.Sym

/-!
# `KeccakOp::of` by autoproof

`KeccakOp::of(op)` (`crates/stable_prover/lean_vm_core/src/tables.rs:413`) of an `Op::Keccak` copies its eight offset
operands, `out_cells`, `in_odd` and `out_odd` into a `KeccakOp` (offsets from 0, then `out_cells`, `in_odd`,
`out_odd` at 32, 33, 34); any other `Op` is `unreachable!`. The `Op` is read as `ExecScalarsDec.kopOf` decodes it.
-/

namespace X86.Auto.KOf

open X86 X86.Sym X86.Cfg X86.Code.F.Of_6f595a76 X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsModel

@[expose] public section

section
variable [XHostV]

def opOf (m : MachineData) : BitVec 64 := reg m .rsi
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The return address's slot. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 0

/-- The `KeccakOp` record at `a` holds `k`. -/
def KRec (d : DataMem) (a : BitVec 64) (k : KOp) : Prop :=
  (∀ i < 8, u32 d (at' a (4 * i)) = k.off i) ∧ (wordN d (at' a 32) 1).toNat = k.oc ∧
    (wordN d (at' a 33) 1).toNat = k.inOdd ∧ (wordN d (at' a 34) 1).toNat = k.outOdd

/-- **The precondition**: an `Op::Keccak` (tag 5) at RSI, a `KeccakOp` slot at RDI, the return address, the three
data memory, not wrapping, apart. -/
structure Pre (m : MachineData) : Prop where
  tag : (wordN m.dmem (opOf m) 1).toNat = 5
  oMap : Mapped m.dmem (opOf m) 40
  oNw : NoWrap (opOf m) 40
  kMap : Mapped m.dmem (outOf m) 36
  kNw : NoWrap (outOf m) 36
  rMap : Mapped m.dmem (B m) 8
  rNw : NoWrap (B m) 8
  ok : Apart (opOf m) 40 (outOf m) 36
  rO : Apart (B m) 8 (opOf m) 40
  rK : Apart (B m) 8 (outOf m) 36

/-- **The postcondition**: the record holds `kopOf` of the `Op`; only the 36 bytes of the slot written; `Saved`. -/
def Post (m m' : MachineData) : Prop :=
  KRec m'.dmem (outOf m) (kopOf m.dmem (opOf m)) ∧ SameOutside m.dmem m'.dmem (InRange (outOf m) 36) ∧ Saved m m'

variable {k : Nat}

/-- A template's narrow load, read from memory (`Link.ev_loadN`, which sits behind a heavy import). -/
theorem ev_loadN {c : Cut} {g : Nat → BitVec 64} {d : MachineData} {r o w : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) (hmap : Mapped d.dmem b n) (ho : o + w ≤ n) :
    (Sym.load r o w).eval (c.envAt k g d) = wordN d.dmem (b + BitVec.ofNat 64 o) w :=
  load_eqN hb hmap ho

omit [XHostV] in
/-- **A copy read back as a word**: bytes `[dOff + o, dOff + o + w)` of region `d` after the leaf are bytes from
`sOff + o` of region `s` before it. -/
theorem copy_wordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {d dOff s sOff n : Nat} (h : copyOk S.mem d dOff s sOff n = true) {bd bs : BitVec 64} {szd szs : Nat}
    (hd : env.regions[d]? = some (bd, szd)) (hdn : dOff + n ≤ szd) (hs : env.regions[s]? = some (bs, szs))
    (hsm : Mapped env.mem0 bs szs) {o w : Nat} (ho : o + w ≤ n) (hss : sOff + n ≤ szs) :
    wordN m.dmem (bd + BitVec.ofNat 64 (dOff + o)) w = wordN env.mem0 (bs + BitVec.ofNat 64 (sOff + o)) w := by
  refine wordN_of_bytes (fun j hj => ?_) (hsm.shift (by omega))
  have := hm.copy h hd hdn hs (i := o + j) (by omega)
  rw [show dOff + (o + j) = (dOff + o) + j by omega, show sOff + (o + j) = (sOff + o) + j by omega,
    X86.Sym.add_ofNat_add, X86.Sym.add_ofNat_add bs] at this
  exact this

omit [XHostV] in
/-- A leaf's narrow word: its symbolic load (`Link.wordN_leaf`). -/
theorem wordN_leaf [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) (hn : n ≤ 8) :
    wordN d.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.loadSym hwf hb hle hn
  unfold wordN
  rw [h.1]
  simp

theorem spec (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := fun m hpre => by
  have hE : At2H k m 0 [] cE (fun _ _ => True) (entryG m 0 []) ⟨m, Host.addrOf k⟩ := by
    have := hpre.ok
    have := hpre.rO
    have := hpre.rK
    unfold Apart at *
    refine entryO (Env.wf_of ⟨⟨hpre.rMap, hpre.rNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by
      show List.Pairwise _ [(B m, 8), (opOf m, 40), (outOf m, 36)]
      refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun _ h => absurd h List.not_mem_nil) .nil))
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      all_goals rcases he with rfl | rfl <;> (unfold Apart; dsimp only; omega)))
      (fun _ _ _ _ _ ho => absurd ho List.not_mem_nil) (fun _ ho => absurd ho List.not_mem_nil)
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    (auto_retW hE [2]
     have hS : ∀ o w, o + w ≤ 32 → wordN st'.data.dmem (outOf m + BitVec.ofNat 64 (0 + o)) w =
         wordN m.dmem (opOf m + BitVec.ofNat 64 (4 + o)) w := fun o w h =>
       copy_wordN hm copyA rfl (by decide) rfl hpre.oMap (by omega) (by omega)
     have hF : ∀ o w, o + w ≤ 3 → wordN st'.data.dmem (outOf m + BitVec.ofNat 64 (32 + o)) w =
         wordN m.dmem (opOf m + BitVec.ofNat 64 (1 + o)) w := fun o w h =>
       copy_wordN hm copyB rfl (by decide) rfl hpre.oMap (by omega) (by omega)
     refine ⟨h1, h2, ⟨fun i hi => ?_, ?_, ?_, ?_⟩, ?_, h3⟩
     · have := congrArg BitVec.toNat (hS (4 * i) 4 (by omega))
       rw [Nat.zero_add] at this
       exact this
     · exact congrArg BitVec.toNat (hF 0 1 (by omega))
     · exact congrArg BitVec.toNat (hF 1 1 (by omega))
     · exact congrArg BitVec.toNat (hF 2 1 (by omega))
     · refine h4.mono fun a h => ?_
       rcases h with h | ⟨r, hr, b, n, hb, h⟩
       · exact absurd (foot_nil h) (by unfold InRange; omega)
       · rw [List.mem_singleton] at hr
         subst hr
         have hb' : some (outOf m, 36) = some (b, n) := hb
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
         exact h)
    (fail "no cut")
    (fail "no call")
    (have ht : (Sym.load 1 0 1).eval (cE.envAt k (entryG m 0 []) m) = 5#64 := by
       rw [ev_loadN (b := opOf m) rfl hpre.oMap (by omega), BitVec.add_zero]
       apply BitVec.eq_of_toNat_eq
       simpa using hpre.tag
     auto_no [ht]
     rw [ht] at hc
     revert hc
     decide +kernel)

end

end

end X86.Auto.KOf
