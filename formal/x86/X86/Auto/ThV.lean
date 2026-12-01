module

public import X86.Auto.PfxDefs

/-!
# `lean_xmss::hash::th` at the Rust level, as views

`th(pp, tw, payload)` with a 32-byte payload: the first two lanes of Keccak-256 of `pp | address(tw) | payload`
(`thH`), the tweak its fields (`Tweak`: `hi`, `lo`, `t`, `step`; `TwAt`: its ten bytes), not its bytes' shuffle.
`PreV`: the window with the return slot and the output owned; the parameter, the tweak, the payload and the round
constants read-only; pure facts. `PostV`: for the tweak the memory holds, the output is `thH`; `Eff` over the window and
the output; `Saved`. `specV` bridges from `xmssTh`'s contract (`XmssTh.Pre`/`Post`, over the hash input's bytes).
-/

namespace X86.Auto.Th

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Auto.Pfx
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.HasherModel (keccak256L)
open X86.Model.Keccak (lane)

@[expose] public section

/-- A tweak's fields. -/
structure Tweak where
  hi : Nat
  lo : Nat
  t : Nat
  step : Nat

/-- `address(tw)`: `lo`'s four bytes, `hi`'s first three, `t | step << 5`, eight zeros. -/
def Tweak.addr (w : Tweak) : List UInt8 :=
  leBytesOf 4 (BitVec.ofNat 64 w.lo) ++ leBytesOf 3 (BitVec.ofNat 64 w.hi) ++
    [UInt8.ofNat w.t ||| UInt8.ofNat w.step <<< 5] ++ List.replicate 8 0

/-- The tweak's ten bytes at `a`: `hi`, `lo` (four bytes each), `t`, `step`. -/
def TwAt (d : DataMem) (a : BitVec 64) (w : Tweak) : Prop :=
  bytesOf d a 10 = leBytesOf 4 (BitVec.ofNat 64 w.hi) ++ leBytesOf 4 (BitVec.ofNat 64 w.lo) ++
    [UInt8.ofNat w.t, UInt8.ofNat w.step]

/-- **`th(pp, tw, payload)`**: the first two lanes of Keccak-256 of `pp | address(tw) | payload`. -/
def thH (pp : List UInt8) (w : Tweak) (pl : List UInt8) : Dg :=
  let s := keccak256L (pp ++ w.addr ++ pl)
  ((lane s 0).toBitVec, (lane s 1).toBitVec)

/-- `tweak(NODE, level, j)`. -/
def node (lev j : Nat) : Tweak := ⟨lev, j, 3, 0⟩

theorem node_addr (lev j : Nat) : (node lev j).addr = addrNode lev j := by
  simp only [Tweak.addr, node, addrNode, show (UInt8.ofNat 3 ||| UInt8.ofNat 0 <<< 5) = 3 by decide +kernel]

section
variable [XHostV] [AllocModel]

/-- **The precondition as views.** -/
structure PreV (d : MachineData) : Prop where
  sep : Sep d.dmem [(XmssTh.F d, 1304), (XmssTh.outOf d, 16)]
    [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32), (tbl rcL, 192)]
  sp : 1296 ≤ (rspOf d).toNat
  al : (rspOf d).toNat % 16 = 8
  df : d.df = false
  ppLt : (HashHasher.ppOf d).toNat + 16 < 2 ^ 64
  plLt : (XmssTh.plOf d).toNat + 32 < 2 ^ 64
  len : XmssTh.plLen d = 32
  rcAt : BytesAt d.dmem (tbl rcL) rcBytes

/-- **The postcondition as views**: the output `th` of the parameter, the tweak's fields and the payload. -/
def PostV (d d' : MachineData) : Prop :=
  (∀ w, TwAt d.dmem (HashHasher.twOf d) w →
    dgAt d'.dmem (XmssTh.outOf d) = thH (HashHasher.ppB d) w (bytesOf d.dmem (XmssTh.plOf d) 32)) ∧
  Eff d.dmem d'.dmem [(XmssTh.F d, 1296), (XmssTh.outOf d, 16)] ∧ Saved d d'

omit [XHostV] [AllocModel] in
/-- The address's bytes from the tweak's fields. -/
theorem addrB_eq {d : MachineData} {w : Tweak} (h : TwAt d.dmem (HashHasher.twOf d) w) :
    HashHasher.addrB d = w.addr := by
  unfold TwAt bytesOf at h
  simp only [leBytesOf, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, -, h4, h5, h6, h7, h8, h9, -⟩ := h
  simp only [HashHasher.addrB, HashHasher.twB, Tweak.addr, leBytesOf, List.range_succ, List.range_zero,
    List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.replicate, h0, h1, h2, h4, h5, h6, h7, h8,
    h9]

omit [XHostV] in
/-- `PostV` from `xmssTh`'s postcondition. -/
theorem postV {d d' : MachineData} (hlen : XmssTh.plLen d = 32) (q : XmssTh.Post d d') : PostV d d' := by
  obtain ⟨he, hs⟩ := postTh q
  refine ⟨fun w hw => ?_, he, hs⟩
  obtain ⟨q0, q1, -⟩ := q
  unfold XmssTh.inp at q0 q1
  rw [hlen, addrB_eq hw] at q0 q1
  unfold dgAt thH
  rw [q0, q1]

/-- **The contract as views**, from `xmssTh`'s. -/
theorem specV {e : Int64} (h : Spec e XmssTh.Pre XmssTh.Post) : Spec e PreV PostV := fun d hp =>
  (h d (preTh hp.sep hp.sp hp.al hp.df hp.ppLt hp.plLt hp.len hp.rcAt)).mono fun _ ⟨a, b, q⟩ =>
    ⟨a, b, postV hp.len q⟩

end

end

end X86.Auto.Th
