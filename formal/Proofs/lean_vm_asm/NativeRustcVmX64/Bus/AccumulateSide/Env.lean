module

public import NativeRustcVmX64.Bus.AccumulateSide.Common
public import NativeRustcVm.Arrays.ReadLemmas

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

@[expose] public section

abbrev In := AccInputOk

variable {m0 : MachineData}

theorem In.sub {a : BitVec 64} {n o k : Nat} (h : In m0 a n) (hk : o + k ≤ n) (hk0 : 0 < k) :
    In m0 (off a o) k := by
  obtain ⟨⟨⟨hm, hw⟩, hs⟩, hf, hc⟩ := h
  have hw' := hw
  change a.toNat + n ≤ 2 ^ 64 at hw'
  have ho : (off a o).toNat = a.toNat + o := toNat_off (by omega)
  refine ⟨⟨⟨fun i hi ↦ by rw [off_add]; exact hm _ (by omega), ?_⟩, ?_⟩, ?_, ?_⟩
  · change (off a o).toNat + k ≤ 2 ^ 64; omega
  · unfold OffStack Apart at hs ⊢; rw [ho]; omega
  · unfold Apart at hf ⊢; rw [ho]; omega
  · unfold Apart at hc ⊢; rw [ho]; omega

theorem allOf_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

theorem allOf_append {α : Type} {P : α → Prop} {l l' : List α} (h : AllOf P l) (h' : AllOf P l') :
    AllOf P (l ++ l') := by
  induction l with
  | nil => exact h'
  | cons a t ih => exact ⟨h.1, ih h.2⟩

variable [Kraken.Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW}

/-- An input byte cannot be among the body's stack or caller-buffer writes. -/
theorem In.keep (h : Pre L rows bl Fm SL m0) {O : BitVec 64 → Prop} {V : Nat → UInt64}
    {D : List (Sym × Nat)} {o : Nat} {m : MachineData} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {a : BitVec 64} {n i : Nat} (hi : In m0 a n) (hil : i < n) :
    m.dmem.get? (off a i) = m0.dmem.get? (off a i) :=
  hst.same _ fun hq ↦ hq.elim
    (fun hq ↦ by
      rcases hO _ hq with hq | hq
      · exact NativeRustcVm.Apart.not_inRange_add hi.2.1 hi.1.1.2 h.forms_nw hil hq
      · exact NativeRustcVm.Apart.not_inRange_add hi.2.2 hi.1.1.2 h.scratchOk.1.2 hil hq)
    fun hq ↦ NativeRustcVm.Apart.not_inRange_add hi.1.2 hi.1.1.2 (noWrap_stackBelow h.stack)
      hil (show (off a i - stackBelow m0 N).toNat < N + 8 from Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))

theorem St.bytes (h : Pre L rows bl Fm SL m0) {O : BitVec 64 → Prop} {V : Nat → UInt64}
    {D : List (Sym × Nat)} {o : Nat} {m : MachineData} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {a : BitVec 64} {n : Nat} (hi : In m0 a n)
    {bs : List UInt8} (hb : NativeRustcVm.BytesAt m0.dmem a bs) (hn : bs.length ≤ n) :
    NativeRustcVm.BytesAt m.dmem a bs :=
  bytesAt_congr hb fun i hil ↦ In.keep h hst hO hi (by omega)

theorem St.word (h : Pre L rows bl Fm SL m0) {O : BitVec 64 → Prop} {V : Nat → UInt64}
    {D : List (Sym × Nat)} {o : Nat} {m : MachineData} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {a : BitVec 64} {n : Nat} (hi : In m0 a n) {j : Nat}
    (hj : j + 8 ≤ n) {w : UInt64} (hw : NativeRustcVm.WordAt m0.dmem (off a j) w) :
    NativeRustcVm.WordAt m.dmem (off a j) w :=
  St.bytes h hst hO (hi.sub hj (by omega)) hw (by rw [NativeRustcVm.length_wordBytes])

/-- The stack arguments are separate from both writable buffers. -/
theorem Pre.argsIn (h : Pre L rows bl Fm SL m0) : In m0 (rspOf m0 + 8#64) 80 := by
  have hl := h.args.2
  have hsp := h.spN
  have ha : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
    omega
  refine ⟨⟨⟨h.args.1, ?_⟩, .inr ?_⟩, Apart.symm' h.fArgs, Apart.symm' h.sArgs⟩
  · change (rspOf m0 + 8#64).toNat + 80 ≤ 2 ^ 64
    rw [ha]; omega
  · change (stackBelow m0 N).toNat + (N + 8) ≤ (rspOf m0 + 8#64).toNat
    rw [ha, stackBelow_toNat hsp]; omega

theorem argWord0 (h : Pre L rows bl Fm SL m0) {i : Nat} (hi : i < 10) :
    NativeRustcVm.WordAt m0.dmem (off (rspOf m0 + 8#64) (8 * i))
      (UInt64.ofBitVec (stackArg m0 i)) := by
  have hs : stackArg m0 i =
      (NativeRustcVm.wordOf m0.dmem (rspOf m0 + 8#64 + BitVec.ofNat 64 (8 * i))).toBitVec := by
    unfold stackArg
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hs]
  show NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (UInt64.toBitVec _))
  rw [UInt64.ofBitVec_toBitVec]
  exact NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.sub h.args.1 (by omega))

theorem St.load (h : Pre L rows bl Fm SL m0) {O : BitVec 64 → Prop} {V : Nat → UInt64}
    {D : List (Sym × Nat)} {o : Nat} {m : MachineData} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {r : Nat} {a : BitVec 64} {n j o' n' : Nat}
    (hi : In m0 a n)
    (hr : ((fb m0, F + 8) :: rest)[r]? = some (off a j, n')) (hle : j + o' + 8 ≤ n)
    {w : UInt64} (hw : NativeRustcVm.WordAt m0.dmem (off a (j + o')) w) :
    (envRo m0 m rest ret vs).load r o' 8 = w.toBitVec := by
  have hword := hst.word h hO hi hle hw
  rw [← off_off] at hword
  exact load_ofMachine (vs := vs) (ret := ret) hr hword

theorem St.arg (h : Pre L rows bl Fm SL m0) {O : BitVec 64 → Prop} {V : Nat → UInt64}
    {D : List (Sym × Nat)} {o : Nat} {m : MachineData} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {i : Nat} (hi : i < 10) :
    (envRo m0 m ((rspOf m0 + 8#64, 80) :: rest) ret vs).load 1 (8 * i) 8 = stackArg m0 i := by
  exact load_ofMachine (vs := vs) (ret := ret) (r := 1) (n := 80) rfl
    (St.word h hst hO h.argsIn (by omega) (argWord0 h hi))

/-- The read-only stack arguments' aliases hold. -/
theorem argAliases_ok {m : MachineData} {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} :
    AllOf (fun p ↦ p.1.eval (envRo m0 m ((rspOf m0 + 8#64, 80) :: rest) ret vs) =
      (envRo m0 m ((rspOf m0 + 8#64, 80) :: rest) ret vs).base p.2.1 +
        BitVec.ofInt 64 p.2.2) argAliases := by
  refine allOf_of fun p hp ↦ ?_
  simp only [argAliases, List.mem_map, List.mem_range] at hp
  obtain ⟨i, -, rfl⟩ := hp
  exact NativeRustcVmX64.Bus.alias_arg (F := F) (d := m) (vars := vs) (ret := ret) i

theorem St.mt {O : BitVec 64 → Prop} {V : Nat → UInt64} {D : List (Sym × Nat)} {m : MachineData}
    (hst : St m0 O V D 8 m)
    {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {sizes : List Nat}
    {labels : List (Label × Nat)} {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)}
    (hr : RegionsOk sizes ((fb m0, F + 8) :: rest))
    (hl : AllOf (fun p ↦ (envRo m0 m rest ret vs).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hb : AllOf (fun p ↦ (p.1.eval (envRo m0 m rest ret vs)).toNat < p.2) bounds)
    (ha : AllOf (fun p ↦ p.1.eval (envRo m0 m rest ret vs) =
      (envRo m0 m rest ret vs).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases) :
    Match (envRo m0 m rest ret vs)
      { init sizes [(.rsp, .ptr 0 8)] labels bounds aliases with
        roRegions := List.range' 1 rest.length } m :=
  match_ofMachine_ro hr ⟨hst.fr.rsp_eval (vars := vs) (ret := ret), trivial⟩ hl hb ha

theorem St.mt_frame {O : BitVec 64 → Prop} {V : Nat → UInt64} {D : List (Sym × Nat)}
    {m : MachineData} (hst : St m0 O V D 8 m) {vs : Nat → BitVec 64} {ret : BitVec 64} :
    Match (envRo m0 m [] ret vs) fS m :=
  St.mt hst ⟨rfl, trivial⟩ trivial trivial trivial

end
end NativeRustcVmX64.Bus.AccumulateSide
