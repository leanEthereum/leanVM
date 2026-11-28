/-
  Rv64mc.Proof.Runtime.FromElemOptW.Vals

  The values `from_elem::<Option<E>>`'s proof carries: three words that store an `Option<E>` (`Trip`: its tag, and its
  payload unless it is `none`), read from the element (`trip_of`), kept by a frame (`opt_frame`), stored as a copy
  (`opt_store`, `arr_store`), and the copies kept by the header's three stores into `sret` (`post_of`, `vecPtr_hdr`).

  ## Main definitions

  * `Trip`

  ## Main results

  * `trip_zero`, `trip_of`, `opt_frame`, `opt_store`, `arr_zero`, `arr_store`, `post_of`, `vecPtr_hdr`
-/

import Rv64mc.Spec.Runtime.FromElemOpt
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Tactic.Heap

namespace Rv64mc.Proof.Runtime.FromElemOptW

open RiscvZkvm.Rv64 Rv64mc.Spec.Transcript LeanVM.Parameters Rv64mc.Proof.Transcript

/-- Words `x`, `y`, `z` stored at `b`, `b + 8`, `b + 16` make `o`: its tag, and its limbs unless `none`. -/
def Trip (o : Option E) (x y z : Word) : Prop :=
  match o with
  | none => x = 0#64
  | some e => x = 1#64 ∧ y = (Model.limbs e).1 ∧ z = (Model.limbs e).2

/-- A zero tag makes `none`, whatever the payload. -/
theorem trip_zero {o : Option E} {x y z y' z' : Word} (h : Trip o x y z) (hx : x = 0#64) : Trip o x y' z' := by
  cases o with
  | none => exact h
  | some e => exact absurd (h.1.symm.trans hx) (by decide)

/-- The words of an `Option<E>`. -/
theorem trip_of {M : MachineState} {a : Word} {o : Option E} (h : OptionEAt M a o) :
    Trip o (M.getMem a) (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) := by
  cases o with
  | none =>
    simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag] at h
    simpa [Trip] using h
  | some e =>
    simp only [OptionEAt, EAt, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, Layouts.OptionE.Some.f0,
      Layouts.E.c0, Layouts.E.c1] at h
    have h1 := h.2.1; have h2 := h.2.2
    simp only [add_ofNat_lit] at h1 h2
    exact ⟨by simpa using h.1, by simpa using h1, by simpa using h2⟩

/-- **An element a caller owns is kept by a call's frame.** -/
theorem opt_frame {env : Env} {m M : MachineState} {top a : Word} {o : Option E} (h : OptionEAt m a o)
    (ho : env.Owned m top a 24) (hF : env.Frame top Tactic.F m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) : OptionEAt M a o := by
  have hk : Keeps m M a 24 := by
    rcases ho.1 with h1 | h1
    · exact hF.keeps_live hnx h1 fun _ _ h => h
    · exact hF.keeps_above hlim h1 fun _ _ h => h
  have h2 := ho.2
  exact OptionEAt.congr h fun k hk' => hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega,
    by rw [toNat_add_ofNat (by omega)]; omega⟩

/-- **A copy stored**: the three words at `b`, `b + 8`, `b + 16` read back as `o`. -/
theorem opt_store {M : MachineState} {b x y z : Word} {o : Option E} (h : Trip o x y z)
    (hb : b.toNat + 24 < 2 ^ 64) : OptionEAt (((M.setMem b x).setMem (b + 8#64) y).setMem (b + 16#64) z) b o := by
  have e8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (b + 16#64).toNat = b.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : b ≠ b + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : b ≠ b + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : b + 8#64 ≠ b + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have g0 : (((M.setMem b x).setMem (b + 8#64) y).setMem (b + 16#64) z).getMem b = x := by
    simp [MachineState.getMem, MachineState.setMem, n1, n2]
  have g8 : (((M.setMem b x).setMem (b + 8#64) y).setMem (b + 16#64) z).getMem (b + 8#64) = y := by
    simp [MachineState.getMem, MachineState.setMem, n3]
  have g16 : (((M.setMem b x).setMem (b + 8#64) y).setMem (b + 16#64) z).getMem (b + 16#64) = z := by
    simp [MachineState.getMem, MachineState.setMem]
  cases o with
  | none =>
    simp only [Trip] at h
    simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag]
    simpa [g0] using h
  | some e =>
    simp only [OptionEAt, EAt, Layouts.OptionE.tagOffset, Layouts.OptionE.Some.tag, Layouts.OptionE.Some.f0,
      Layouts.E.c0, Layouts.E.c1, add_ofNat_lit]
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by simpa [g0] using h1, ?_, ?_⟩
    · rw [show b + BitVec.ofNat 64 (8 + 0) = b + 8#64 from rfl, g8, h2]
    · rw [show b + BitVec.ofNat 64 (8 + 8) = b + 16#64 from rfl, g16, h3]

/-- No copies. -/
theorem arr_zero {M : MachineState} {q : Word} {o : Option E} {j : Nat} (h : j = 0) :
    ArrayAt Layouts.OptionE.byteSize OptionEAt M q (List.replicate j o) := fun k hk => by
  subst h; simp at hk

/-- **One more copy**: three stores at `q + 24 j` add copy `j`, keeping the copies below. -/
theorem arr_store {M : MachineState} {q b x y z : Word} {o : Option E} {j : Nat}
    (hA : ArrayAt Layouts.OptionE.byteSize OptionEAt M q (List.replicate j o)) (h : Trip o x y z)
    (hb : b.toNat = q.toNat + 24 * j) (hlt : q.toNat + 24 * (j + 1) < 2 ^ 64) :
    ArrayAt Layouts.OptionE.byteSize OptionEAt (((M.setMem b x).setMem (b + 8#64) y).setMem (b + 16#64) z) q
      (List.replicate (j + 1) o) := by
  have e8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (b + 16#64).toNat = b.toNat + 16 := toNat_add_ofNat (by omega)
  intro k hk
  rw [List.length_replicate] at hk
  simp only [List.getElem_replicate]
  have ek : (q + BitVec.ofNat 64 (Layouts.OptionE.byteSize * k)).toNat = q.toNat + 24 * k :=
    toNat_add_ofNat (by simp only [Layouts.OptionE.byteSize]; omega)
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
  · have hk0 := hA k (by rw [List.length_replicate]; exact hk)
    simp only [List.getElem_replicate] at hk0
    refine OptionEAt.congr hk0 fun c hc => ?_
    have ec : (q + BitVec.ofNat 64 (Layouts.OptionE.byteSize * k) + BitVec.ofNat 64 c).toNat =
        q.toNat + 24 * k + c := by rw [toNat_add_ofNat (by rw [ek]; omega), ek]
    rw [getMem_setMem_gt (by rw [ec, e16]; omega), getMem_setMem_gt (by rw [ec, e8]; omega),
      getMem_setMem_gt (by rw [ec]; omega)]
  · rw [hk] at ek ⊢
    have eb : q + BitVec.ofNat 64 (Layouts.OptionE.byteSize * j) = b := BitVec.eq_of_toNat_eq (by rw [ek, hb])
    rw [eb]
    exact opt_store h (by omega)

/-- **The copies kept by the header's stores** into `sret` (`a`, a caller's, apart from the buffer). -/
theorem post_of {env : Env} {m M : MachineState} {top a c q l : Word} {n : Nat} {o : Option E}
    (ho : env.Owned m top a 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hfr : n = 0 ∨ (env.next m).toNat ≤ q.toNat) (hq : n = 0 ∨ q.toNat + 24 * n ≤ env.heapEnd.toNat)
    (hA : Sumcheck.OptionsAt M q (List.replicate n o)) :
    Sumcheck.OptionsAt (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) q (List.replicate n o) := by
  have hlay := env.layout
  have h2 := ho.2
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  refine ⟨hA.1, fun k hk => OptionEAt.congr (hA.2 k hk) fun d hd => ?_⟩
  rw [List.length_replicate] at hk
  have hq' := hA.1
  simp only [List.length_replicate, Layouts.OptionE.byteSize] at hq'
  have ek1 : (q + BitVec.ofNat 64 (Layouts.OptionE.byteSize * k)).toNat = q.toNat + 24 * k :=
    toNat_add_ofNat (by simp only [Layouts.OptionE.byteSize]; omega)
  have ek : (q + BitVec.ofNat 64 (Layouts.OptionE.byteSize * k) + BitVec.ofNat 64 d).toNat =
      q.toNat + 24 * k + d := by
    rw [toNat_add_ofNat (by rw [ek1]; omega), ek1]
  have hap : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 →
      x ≠ q + BitVec.ofNat 64 (Layouts.OptionE.byteSize * k) + BitVec.ofNat 64 d := by
    intro x hx
    refine Tactic.ne_of_toNat ?_
    rw [ek]
    rcases hfr with h0 | h0
    · omega
    rcases hq with h1 | h1
    · omega
    rcases ho.1 with h3 | h3 <;> omega
  rw [MachineState.getMem_setMem_ne (hap _ (by omega)).symm, MachineState.getMem_setMem_ne (hap _ (by omega)).symm,
    MachineState.getMem_setMem_ne (hap _ (by omega)).symm]

/-- The header's pointer after its three stores. -/
theorem vecPtr_hdr {M : MachineState} {a c q l : Word} (ha : a.toNat + 24 < 2 ^ 64) :
    vecPtr (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) a = q := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have n3 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  simp only [vecPtr, Layouts.Vec.ptr]
  rw [MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Runtime.FromElemOptW
