module

public import Kraken.AArch64.OmniSemantics
public import Bridge.Elf.Infix

/-!
# A program laid out in memory, for AArch64

Kraken's x86-64 reasoned about a program through `Host` (`Kraken/X64/WP/Host.lean`, removed by
upstream pull request 339): a program and a layout in which two directives at one address are at one
offset. Kraken has no such module for AArch64; this is its transcription to Kraken's AArch64
`Executable` and to its layout, a class on the program (`Kraken.Layout p`), with the one-directive
step `Host.eventually_of_interp` (Kraken's x86-64 `WP/Basic.lean`), as `Bridge.Elf.X64.Host` is
for x86-64.
-/

namespace NativeRustcArm

private theorem takeWhile_eq_take_of {α : Type _} {p : α → Bool} {l : List α} {n : Nat}
    (hprior : ∀ k, k < n → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[n]? = some c → p c = false) :
    l.takeWhile p = l.take n := by
  rw [List.takeWhile_eq_take_findIdx_not]
  by_cases hn : n < l.length
  · rw [(List.findIdx_eq hn).mpr ⟨by simp [hhead _ (List.getElem?_eq_getElem hn)],
      fun k hk => by simp [hprior k hk _ (List.getElem?_eq_getElem (by omega))]⟩]
  · rw [(List.take_of_length_le (Nat.le_of_not_lt hn) : l.take n = l), List.take_of_length_le]
    refine Nat.le_of_eq (List.findIdx_eq_length.mpr fun x hx => ?_).symm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [hprior i (by omega) _ (List.getElem?_eq_getElem hi)]

private theorem exists_least_le {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k, k < j → ¬P k := by
  induction n using Nat.strongRecOn with
  | ind n ih => grind

/-- A program and its layout, in which two directives at the same address are at the same offset. -/
public class Host where
  /-- The program. -/
  prog : Program
  /-- Its layout. -/
  layout : Kraken.Layout prog
  /-- Two directives at the same address have the same offset in the executable. -/
  addr_determines_offset : ∀ j k, (layout.apply prog).addrOf j = (layout.apply prog).addrOf k →
    (layout.apply prog).sizeBefore j = (layout.apply prog).sizeBefore k

public instance [Host] : Kraken.Layout Host.prog := Host.layout

/-- The laid out program. -/
@[expose] public def Host.exe [Host] : Executable := Host.prog.toExecutable

/-- The address of the program's `k`th directive. -/
@[expose] public def Host.addrOf [Host] (k : Nat) : Int64 := Host.exe.addrOf k

public instance [Host] : Kraken.Labels := Kraken.Executable.labels Host.exe

public theorem Host.sizeBefore_eq_of_addrOf_eq [Host] {j k : Nat}
    (h : Host.addrOf j = Host.addrOf k) : Host.exe.sizeBefore j = Host.exe.sizeBefore k :=
  Host.addr_determines_offset j k h

public theorem Host.exe_getElem? [Host] (i : Nat) :
    Host.exe.program[i]? =
      Host.prog[i]?.map (fun d => {directive := d, size := Host.layout.size i}) :=
  Kraken.Layout.apply_getElem? _ _

public theorem Host.addrOf_succ [Host] {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) :
    Host.addrOf (k + 1) = Host.addrOf k + .ofNat (Host.layout.size k) :=
  Kraken.Executable.addrOf_succ _ (c := {directive := d, size := Host.layout.size k})
    (by rw [Host.exe_getElem?, hd]; rfl)

section
variable [Host]

/-- At the address of a directive of positive size, the directives are zero-size ones and then it. -/
public theorem Host.directivesAtAddress_addrOf {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) :
    Kraken.ZeroSizePrefix (Host.exe.directivesAtAddress (Host.addrOf k))
      [{directive := d, size := Host.layout.size k}] := by
  let e := Host.exe
  have hc : e.program[k]? = some {directive := d, size := Host.layout.size k} := by
    simp [e, Host.exe_getElem?, hd]
  obtain ⟨j, hjk, hj, hmin⟩ := exists_least_le (P := fun i => e.addrOf i = e.addrOf k) rfl
  have hsize : e.sizeBefore j = e.sizeBefore k := Host.sizeBefore_eq_of_addrOf_eq hj
  have hpre (c') (hc' : c' ∈ (e.program.drop j).take (k - j)) : c'.size = 0 := by
    have := e.sizeBefore_add j (k - j)
    rw [Nat.add_sub_cancel' hjk] at this
    have hsum : (((e.program.drop j).take (k - j)).map (·.size)).sum = 0 := by omega
    exact List.sum_eq_zero_iff_forall_eq_nat.mp hsum _ (List.mem_map_of_mem hc')
  have haddr (m : Nat) (hjm : j ≤ m) (hmk : m ≤ k) : e.addrOf m = e.addrOf k := by
    grind [Kraken.Executable.addrOf, e.sizeBefore_mono hjm, e.sizeBefore_mono hmk]
  have hnext : e.addrOf (k + 1) ≠ e.addrOf k := fun h => by
    have : e.sizeBefore (k + 1) = e.sizeBefore k := Host.sizeBefore_eq_of_addrOf_eq h
    grind
  refine ⟨(e.program.drop j).take (k - j), ?_, hpre⟩
  rw [Kraken.Executable.directivesAtAddress, Host.addrOf,
    Kraken.Executable.withAddresses_dropWhile_addrOf _ j k hj hmin]
  rw [takeWhile_eq_take_of (n := k - j + 1)]
  · rw [List.map_take, List.map_drop, Kraken.Executable.withAddresses_map_snd, List.take_add_one,
      List.getElem?_drop, Nat.add_sub_cancel' hjk, hc, Option.toList]
  · grind [Kraken.Executable.getElem?_withAddresses_eq, Kraken.Executable.sizeBefore_mono]
  · grind [Kraken.Executable.getElem?_withAddresses_eq]

/-- One directive of the program, run from its address: the machine inevitably reaches what the
directive's semantics leads to. -/
public theorem Host.eventually_of_interp {k : Nat} {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : @Post MachineState} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  match hsize : Host.layout.size k with
  | 0 =>
    apply Eventually.done
    have haddr : Host.addrOf (k + 1) = Host.addrOf k := by simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.All] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold step1 Executable.step
    dsimp only
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

end

end NativeRustcArm
