/-
  LeanPcs.Kit

  leanPCS's hash kit: SHAKE256-320, a root as two scalars.
-/

module

public import LeanVM.Pcs.RomCalls
public import LeanVM.Protocol.OpenPruned

/-!
# leanPCS's hash kit

leanPCS's Merkle trees and seed are of SHAKE256-320, digests of five words, whose messages carry
the suffix byte `shakeTag` in the hash oracle; a commitment's root travels in the proof and in the
sponge as two scalars (`rootScalars`, read by `takeRoot`). This is the hash kit `kit` at which the
random-oracle theorem of the compiled verifier (`LeanVM.Protocol.Compile.Rom`) reads leanPCS's
verifier (`LeanPcs.run_eq`, in `LeanVM.Pcs.WithHash`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- The root two scalars encode: the three words of the first, then the first two of the
second. -/
def rootOfScalars (scalars : E × E) : Digest320 :=
  #v[scalars.1.c0.lane, scalars.1.c1.lane, scalars.1.c2.lane, scalars.2.c0.lane,
    scalars.2.c1.lane]

/-- The scalars of a root encode it. -/
theorem rootOfScalars_rootScalars (root : Digest320) :
    rootOfScalars (rootScalars root) = root := by
  obtain ⟨⟨l⟩, hl⟩ := root
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- The 48 bytes a root takes in a proof: its two scalars. -/
def rootBytes (root : Digest320) : Bytes :=
  (rootScalars root).1.toBytes ++ (rootScalars root).2.toBytes

private theorem length_toBytes (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, wordBytes]

theorem length_rootBytes (root : Digest320) : (rootBytes root).length = 48 := by
  rw [rootBytes, List.length_append, length_toBytes, length_toBytes]

/-- **A root read from a proof**: it is the root its two scalars encode, they are its scalars, and
what is left is a suffix, 48 bytes shorter. -/
theorem takeRoot_eq_some {bytes rest : Bytes} {root : Digest320} {low high : E}
    (h : takeRoot bytes = some (root, low, high, rest)) :
    rootScalars root = (low, high) ∧ ∃ pre : Bytes, pre.length = 48 ∧ bytes = pre ++ rest := by
  simp only [takeRoot, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨low', b0⟩, h0, ⟨high', b1⟩, h1, u, hg, h⟩ := h
  have hc : high'.c2 = 0 := by
    by_contra hne
    simp [guard, hne] at hg
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨p0, hl0, rfl⟩ := takeScalar_eq_some h0
  obtain ⟨p1, hl1, rfl⟩ := takeScalar_eq_some h1
  refine ⟨?_, p0 ++ p1, by simp [hl0, hl1], by simp⟩
  rw [rootScalars]
  refine Prod.ext rfl ?_
  show E.ofLimbs high'.c0 high'.c1 0 = high'
  rw [← hc]

/-- A root's bytes are read back, with its scalars. -/
theorem takeRoot_rootBytes (root : Digest320) (rest : Bytes) :
    takeRoot (rootBytes root ++ rest) =
      some (root, (rootScalars root).1, (rootScalars root).2, rest) := by
  have hg : guard ((rootScalars root).2.c2 = 0) = some () := by simp [guard, rootScalars]
  simp only [takeRoot, rootBytes, List.append_assoc, takeScalar_toBytes_append, bind,
    Option.bind_some, hg, pure]
  exact congrArg (fun r ↦ some (r, _)) (rootOfScalars_rootScalars root)

/-- **leanPCS's hash kit**: SHAKE256-320, whose messages carry the suffix byte `shakeTag` in the
hash oracle; a root is the 48 bytes of its two scalars in the proof, and those scalars in the
sponge. -/
def kit : HashKit 5 where
  tag := [shakeTag]
  takeRoot bytes := (takeRoot bytes).map fun r ↦ (r.1, r.2.2.2)
  rootBytes := rootBytes
  rootLength := 48
  scalars := rootScalars
  ofScalars := rootOfScalars
  ofScalars_scalars := rootOfScalars_rootScalars
  takeRoot_eq_some h := by
    obtain ⟨⟨root, low, high, rest⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact (takeRoot_eq_some ht).2
  takeRoot_rootBytes root rest := by rw [takeRoot_rootBytes]; rfl
  length_rootBytes := length_rootBytes
  rootLength_pos := by norm_num
  width_le := by norm_num

@[simp] theorem kit_tag : kit.tag = [shakeTag] := rfl

@[simp] theorem kit_scalars : kit.scalars = rootScalars := rfl

@[simp] theorem kit_ofScalars : kit.ofScalars = rootOfScalars := rfl

/-- The kit reads a root as `takeRoot` does, the scalars dropped. -/
theorem kit_takeRoot (bytes : Bytes) :
    kit.takeRoot bytes = (takeRoot bytes).map fun r ↦ (r.1, r.2.2.2) := rfl

/-- The kit's call to the hash is the call to SHAKE256-320. -/
theorem kit_callHash : kit.callHash = callShake := rfl

/-- The calls of the kit's width are leanPCS's. -/
theorem hashCalls_eq : HashCalls 5 = PcsCalls := rfl

/-- The state of a run of leanPCS's verifier as the state of a run at the kit. -/
def PcsState.toRun (s : PcsState) : RunState 5 := ⟨s.sponge, s.proof, s.roots⟩

/-- The state of a run at the kit as the state of a run of leanPCS's verifier. -/
def _root_.LeanVM.Protocol.Compile.RunState.toPcs (s : RunState 5) : PcsState :=
  ⟨s.sponge, s.proof, s.roots⟩

@[simp] theorem PcsState.toPcs_toRun (s : PcsState) : s.toRun.toPcs = s := rfl

@[simp] theorem toRun_toPcs (s : RunState 5) : s.toPcs.toRun = s := rfl

end LeanPcs

end
