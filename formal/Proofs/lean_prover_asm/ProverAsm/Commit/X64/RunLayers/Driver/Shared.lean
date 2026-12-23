module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallKit

/-!
# `run_layers`' driver: the facts every closure's precondition shares

At a call from the frame's base, for a block `bl` of `len` bytes of the buffer: the table of `standard(dim)`
(`ntt_call`), `twiddle`'s tables and the closure's shuffle table (`tables_call`, `tablesApart_call`), `memcpy`'s
slot (`got_call`), as the closures' preconditions state them.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- A range apart from the buffer is apart from a range in it. -/
theorem apart_sub {x b bl : BitVec 64} {n m len : Nat} (h : Apart x n b m) (h1 : b.toNat ≤ bl.toNat)
    (h2 : bl.toNat + len ≤ b.toNat + m) : Apart x n bl len := by
  unfold Apart at *; omega

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- A block of the buffer. -/
abbrev InBuf (a : RunLayersArgs) (bl : BitVec 64) (len : Nat) : Prop :=
  a.bufPtr.toNat ≤ bl.toNat ∧ bl.toNat + len ≤ a.bufPtr.toNat + bufLen a

/-- **The table of `standard(dim)`** at a call. -/
theorem ntt_call (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) {bl : BitVec 64} {len : Nat} (hbl : InBuf a bl len) :
    ∃ ev tb, NttAt d.dmem (reg m0 .rdi) ev tb a.dim ∧
      ∀ r ∈ nttRegions (reg m0 .rdi) ev tb a.dim, OffStack d Sc r.1 r.2 ∧ Apart r.1 r.2 bl len := by
  obtain ⟨-, -, -, -, -, -, ⟨ev, tb, hntt, hoff, hap⟩, -⟩ := id h
  exact ⟨ev, tb, hntt.agree fun r hr => agree_call h hb (hoff r hr) (hap r hr),
    fun r hr => ⟨offStack_224 h hd hSc (hoff r hr), apart_sub (hap r hr) hbl.1 hbl.2⟩⟩

omit [Host] in
/-- `twiddle`'s tables and a shuffle table of `run_layers`'. -/
theorem tab_mem {tab : Label} (ht : (tab, layersShuffleBytes) ∈ runLayersTables) :
    ∀ t ∈ twiddleTables ++ [(tab, layersShuffleBytes)], t ∈ runLayersTables := fun t hm => by
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ hm
  · rw [List.mem_singleton] at hm; exact hm ▸ ht

/-- **The tables** at a call. -/
theorem tables_call (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) (hk : Kept m0.dmem d.dmem) {tab : Label} (ht : (tab, layersShuffleBytes) ∈ runLayersTables) :
    TablesAt d Sc (twiddleTables ++ [(tab, layersShuffleBytes)]) := fun t htm => by
  obtain ⟨-, -, -, htabs, hapt, -⟩ := id h
  have hm := tab_mem ht t htm
  obtain ⟨hby, hma, ho, hal⟩ := (htabs t hm).parts
  have hap := hapt t hm
  unfold Apart at hap
  exact .of_parts (BytesAt.agree hby (agree_call h hb ho (by unfold Apart bufLen; omega)))
    (fun i hi => hk _ (hma i hi)) (offStack_224 h hd hSc ho) hal

/-- **The tables apart from a block** of the buffer. -/
theorem tablesApart_call (h : RunLayersPre S a m0) {tab : Label} (ht : (tab, layersShuffleBytes) ∈ runLayersTables)
    {bl : BitVec 64} {len : Nat} (hbl : InBuf a bl len) :
    TablesApart bl len (twiddleTables ++ [(tab, layersShuffleBytes)]) := fun t htm => by
  obtain ⟨-, -, -, -, hapt, -⟩ := id h
  have hap := hapt _ (tab_mem ht t htm)
  obtain ⟨h1, h2⟩ := hbl
  unfold Apart at hap ⊢
  unfold bufLen at h2
  omega

/-- **`memcpy`'s slot** at a call. -/
theorem got_call (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) {bl : BitVec 64} {len : Nat} (hbl : InBuf a bl len) :
    GotAt d Sc [(bl, len)] ["memcpy"] := by
  obtain ⟨-, -, -, -, -, hgot, -⟩ := id h
  obtain ⟨hby, hnw, hst, har⟩ := hgot.1 "memcpy" (by simp)
  have ho : OffStack m0 S (gotAddr "memcpy") 8 := ⟨hnw, hst⟩
  have hab := har _ List.mem_cons_self
  refine ⟨fun l hl => ?_, by simp⟩
  simp only [List.mem_singleton] at hl
  subst hl
  refine ⟨hby.agree ?_, hnw, (offStack_224 h hd hSc ho).2, fun x hx => ?_⟩
  · rw [Int.toBytes_length]
    exact agree_call h hb ho (by unfold bufLen; exact hab)
  · simp only [List.mem_singleton] at hx
    subst hx
    exact apart_sub hab hbl.1 hbl.2

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
