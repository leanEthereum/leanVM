module

public import Bridge.Elf.X64.Host
public import Elf.MemMono
import all Elf.X64.Frame

/-!
# A block run by Kraken's semantics, on the machine (x86-64)

The field tactics (`ProverAsm.FieldLanes64.Tactic`) prove a block's run as `Directives.interp` of
its directives with their sizes, from any position, into a continuation. `eventually_of_directives`
turns that, for the block placed at `k` in a `Host` (its sizes `sizesFrom k`, the continuation that
stops), into the machine's run (`Eventually (step1 Host.exe)`); `foldl_sizesFrom` gives the address
the run ends at, past the block. `Directive.interp_cont` changes a directive's continuations: every
instruction passes its state to them unchanged (`directive_interp_frame`, the memory framed by
itself). It covers blocks the symbolic executor does not follow (`vpshufb` by a mask that is not a
literal, `vpextrq`). From `eventually_of_directives` of b-mlepar (fb13c25e88).
-/

namespace ProverX64V3Clmul

open NativeRustc NativeRustcX64

public section

/-- Memory frames of a memory with itself are equality. -/
private theorem memFrame_self_eq {d₀ d₁ d₂ : DataMem} (h : MemFrame d₀ d₀ d₁ d₂) : d₂ = d₁ := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  cases h1 : d₁.get? p with
  | some b => exact h.sub p b h1
  | none =>
    have h0 := (h.dom p).mp h1
    rw [h.out p h0, h0]

theorem Directive.interp_cont [Kraken.Labels] (d : Directive) (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁, (next₁ m₁).All P → (next₂ m₁).All Q)
    (hjmp : ∀ a m₁, (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q)
    (h : (d.interp m p next₁ jmp₁).All P) : (d.interp m p next₂ jmp₂).All Q := by
  have := directive_interp_frame (d₀ := m.dmem) (d₂₀ := m.dmem) d p (m := m) (d₂ := m.dmem)
    (MemFrame.init (MemSub.refl _)) (next₁ := next₁) (next₂ := next₂) (jmp₁ := jmp₁) (jmp₂ := jmp₂)
    (P := P) (Q := Q)
    (fun m₁ d₂' hf h' ↦ by rw [memFrame_self_eq hf]; exact hnext m₁ h')
    (fun a m₁ d₂' hf h' ↦ by rw [memFrame_self_eq hf]; exact hjmp a m₁ h') h
  simpa using this

variable [Host]

/-- The sizes of the `n` directives from the `k`th. -/
@[expose] def sizesFrom (k n : Nat) : List Nat := (List.range n).map fun i ↦ Host.layout.size (k + i)

/-- The sizes as the field specs take them, `List.ofFn` of the sizes. -/
theorem sizesFrom_eq_ofFn (k n : Nat) :
    sizesFrom k n = List.ofFn (fun i : Fin n ↦ Host.layout.size (k + i.val)) := by
  apply List.ext_getElem (by simp [sizesFrom])
  intro i h1 h2
  simp [sizesFrom]

theorem sizesFrom_succ (k n : Nat) :
    sizesFrom k (n + 1) = Host.layout.size k :: sizesFrom (k + 1) n := by
  simp only [sizesFrom, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1
  omega

/-- **A block run by Kraken's semantics, from its address**: where `Directives.interp` of the
block placed at `k`, with the directives' sizes and a continuation that stops, leads to `Q`, the
machine inevitably reaches `Q`. -/
theorem eventually_of_directives : ∀ {ds : List Directive} {k : Nat}, ds.IsInfixAt Host.prog k →
    ∀ {s : MachineData} {Q : MachineState → Prop},
    (Directives.interp (List.zipWith Kraken.Sized.mk ds (sizesFrom k ds.length)) s (Host.addrOf k)
      (fun a s' ↦ .done ⟨s', a⟩)).All Q →
    Eventually (step1 Host.exe) Q ⟨s, Host.addrOf k⟩
  | [], _, _, _, _, h => .done _ h
  | d :: ds, k, hk, s, Q, h => by
    obtain ⟨hd, hk'⟩ := hk.cons
    rw [List.length_cons, sizesFrom_succ, List.zipWith_cons_cons, Directives.interp,
      ← Host.addrOf_succ hd] at h
    refine eventually_trans _ _ _ _ (Host.eventually_of_interp hk
      (post := fun st ↦ Eventually (step1 Host.exe) Q st)
      (Directive.interp_cont d _ (P := Q) (jmp₁ := fun a s' ↦ .done ⟨s', a⟩) (fun m₁ h' ↦ ?_)
        (fun a m₁ h' ↦ .done _ h') h)) fun _ h ↦ h
    exact eventually_of_directives hk' h'

/-- Where the sizes of a placed block take its address: past its end. -/
theorem foldl_sizesFrom : ∀ {ds : List Directive} {k : Nat}, ds.IsInfixAt Host.prog k →
    (sizesFrom k ds.length).foldl (fun p n ↦ p + Int64.ofNat n) (Host.addrOf k) =
      Host.addrOf (k + ds.length)
  | [], _, _ => rfl
  | d :: ds, k, hk => by
    obtain ⟨hd, hk'⟩ := hk.cons
    rw [List.length_cons, sizesFrom_succ, List.foldl_cons, ← Host.addrOf_succ hd,
      foldl_sizesFrom hk', Nat.add_assoc, Nat.add_comm 1]

end

end ProverX64V3Clmul
