module

public import ProverAsm.Commit.X64.Merkle.EdgeM

/-!
# What `MerkleBuilder::new`'s later edges keep

From `cM` on, the leaf hasher sits at frame offset `336` to `560`. A walk writes the frame's `[0, 608)` but
not those bytes (`keptOk`), and a runtime call writes none of the frame (`ent_call`): `lh_walk` and
`lh_call` carry the leaf hasher across them (`lh_congr`). Also the frame's base from a cut's region `0`
(`region0_of`) and RSP at a call (`rsp_call`).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Model.Merkle

public section

theorem bytesAt_congr {d d' : DataMem} {a a' : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a' bs := fun i hi => (hs i hi).trans (h i hi)

theorem usizeAt_congr {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hs : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' n :=
  ⟨h.1, bytesAt_congr h.2 fun i hi => hs i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)⟩

/-- **The leaf hasher** is in its 224 bytes: at `p'` in `d'` if they are `d`'s at `p`. -/
theorem lh_move {d d' : DataMem} {p p' : BitVec 64} {h : LeafHasher} (hl : LeafHasherAt d p h)
    (hs : ∀ i < 224, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    LeafHasherAt d' p' h := by
  have hoff : ∀ o n, o + n ≤ 224 → ∀ i < n,
      d'.get? (off p' o + BitVec.ofNat 64 i) = d.get? (off p o + BitVec.ofNat 64 i) := fun o n hon i hi => by
    rw [addr_add, addr_add]
    exact hs _ (by omega)
  have hlen : (stateBytes (zeroPrefix LeanVM.Semantics.keccakF1600 h.zeroBlocks)).length = 200 :=
    length_lanesBytes _
  dsimp only [LeafHasherAt] at hl ⊢
  obtain ⟨hrow, hrest⟩ := hl
  refine ⟨usizeAt_congr hrow (hoff 8 8 (by omega)), ?_⟩
  split_ifs at hrest ⊢
  · exact ⟨usizeAt_congr hrest.1 fun i hi => hs i (by omega),
      bytesAt_congr hrest.2 (by rw [hlen]; exact hoff 16 200 (by omega))⟩
  · exact ⟨usizeAt_congr hrest.1 fun i hi => hs i (by omega), usizeAt_congr hrest.2.1 (hoff 16 8 (by omega)),
      bytesAt_congr hrest.2.2 (by rw [hlen]; exact hoff 24 200 (by omega))⟩

/-- **The leaf hasher** is in its 224 bytes. -/
theorem lh_congr {d d' : DataMem} {p : BitVec 64} {h : LeafHasher} (hl : LeafHasherAt d p h)
    (hs : ∀ i < 224, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    LeafHasherAt d' p h :=
  lh_move hl hs

/-- A cut's region `0`, the frame. -/
theorem region0_of [Host] {c : Cut2} (h : c.rs[0]? = some (17, 616)) {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} : (c.envAt k g d).regions[0]? = some (g 17, 616) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h]
  rfl

/-- **A walk keeps the leaf hasher** when it writes none of its bytes. -/
theorem lh_walk [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {b : BitVec 64}
    (hb : env.regions[0]? = some (b, 616)) (hw : keptOk S 0 336 224 = true) {h : LeafHasher}
    (hl : LeafHasherAt env.mem0 (b + BitVec.ofNat 64 336) h) : LeafHasherAt d.dmem (b + BitVec.ofNat 64 336) h :=
  lh_congr hl fun _ hi => kept_get hm hb (by decide) hw hi

variable [Host] {k : Nat} {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- RSP at a call from a cut: the frame's base. -/
theorem rsp_call {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {S1 : SState} {d1 : MachineData}
    (h0 : (c.envAt k g d).regions[0]? = some (g 17, 616)) (hm : Match (c.envAt k g d) S1 d1)
    (hr : S1.reg .rsp = some (.ptr 0 0)) (hb : g 17 = rspOf m0 - BitVec.ofNat 64 608) :
    rspOf d1 = rspOf m0 - BitVec.ofNat 64 608 := by
  rw [rspOf, hm.regs .rsp _ hr]
  show (c.envAt k g d).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq h0, hb]
  exact BitVec.add_zero _

/-- **A runtime call keeps a byte that was data memory at the entry, none of the runtime's and off the
callees' stack.** -/
theorem ent_call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ σ' : RtState}
    {d1 d2 : MachineData} (hf : RtF rt σ0 m0 σ d1.dmem) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608) (hpost : RtPost rt Srt σ σ' (fun _ ↦ False) d1 d2)
    {a : BitVec 64} (ha : Ent Srt σ0 m0 a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 a fun h => ?_
  rcases h with h | h | h | h
  · exact ent_notOwn hf ha h
  · exact ha.2.2 (scratch_sub hpre hS hrsp (Nat.le_max_left _ _) h)
  · exact h
  · have := hk a ha.1
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A runtime call keeps the leaf hasher.** -/
theorem lh_call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ σ' : RtState}
    {d1 d2 : MachineData} (hf : RtF rt σ0 m0 σ d1.dmem) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608) (hpost : RtPost rt Srt σ σ' (fun _ ↦ False) d1 d2)
    {g : Nat → BitVec 64} (hb : g 17 = rspOf m0 - BitVec.ofNat 64 608) {h : LeafHasher}
    (hl : LeafHasherAt d1.dmem (g 17 + BitVec.ofNat 64 336) h) :
    LeafHasherAt d2.dmem (g 17 + BitVec.ofNat 64 336) h :=
  lh_congr hl fun i hi => by
    rw [addr_add, hb]
    exact ent_call hpre hS hf hk hrsp hpost (frame_ent hpre hS (by omega))

end

end ProverAsm.Commit.X64.Merkle
