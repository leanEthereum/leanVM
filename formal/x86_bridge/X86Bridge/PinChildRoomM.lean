module

public import X86Bridge.PinChildRoomL
public import X86.Model.Aggregation.NodeChild

/-!
# A machine holding a child's values

`roomM (lay nT iv kb pi pv)`: `EndGate.imgW` (the image loaded) over the child's values written from `2 ^ 42`, RDI the
closure: the closure's words (`clB`), `public_inputs`' header and child 0's statement, `kbc`, the guest record (its
bytecode length and IV), child 0's record with its proof record, the phases' headers, then the stream, the paths, the
leaves and the siblings, each phase, path and leaf in a block of fixed size (`Fits`: at most 8192 stream entries,
8 phases of 256 paths, 128 leaf words and 64 siblings of 32 bytes). `holds_room`: it holds the values at slot 0.
-/

@[expose] public section

namespace X86Bridge.Pin

open X86
open X86.Pilot.NodeAggModel (ProofV)
open X86.Pilot.ToBytes (Path)
open X86.Pilot.FieldPowers (lo hi)

/-- Phase `k` of `pv`, empty past the last. -/
def phK (pv : ProofV) (k : ℕ) : List Path := pv.phases.getD k []

/-- Path `j` of phase `k`. -/
def pthK (pv : ProofV) (k j : ℕ) : Path := (phK pv k).getD j ⟨0, [], []⟩

/-- The leaf's and the siblings' offsets of path `j` of phase `k`. -/
def leafA (k j : ℕ) : ℕ := 266240 + k * 262144 + j * 1024
def sibA (k j : ℕ) : ℕ := 2363392 + k * 524288 + j * 2048

/-- A path's record (`ToBytes.pathAt`): the leaf's pointer and length, the siblings' pointer and count, the index. -/
def pathRec (pv : ProofV) (k j : ℕ) : List UInt8 :=
  wl [0, aN (leafA k j), BitVec.ofNat 64 (pthK pv k j).leaf.length, 0, aN (sibA k j),
    BitVec.ofNat 64 (pthK pv k j).sibs.length, BitVec.ofNat 64 (pthK pv k j).idx]

/-- A phase's header: its paths' pointer and count. -/
def hdr (pv : ProofV) (k : ℕ) : List UInt8 := wl [0, aN (135168 + k * 16384), BitVec.ofNat 64 (phK pv k).length]

/-- The closure's words: `public_inputs` (8), the children (16), the guest (32), `kbc` (40). -/
def clB : List UInt8 := wl [0, aN 64, aN 512, 0, aN 256, aN 128]

def piHdr : List UInt8 := wl [0, aN 96, 2]

def piEl (pi : List X86.Model.V) : List UInt8 := blocks 2 16 fun t => wl [lo (pi.getD t 0), hi (pi.getD t 0)]

def gRec (nT : ℕ) (iv : List UInt8) : List UInt8 := List.replicate 120 0 ++ wl [BitVec.ofNat 64 nT] ++ iv

def prRec (pv : ProofV) : List UInt8 :=
  wl [0, aN 4096, BitVec.ofNat 64 pv.stream.length, 0, aN 1024, BitVec.ofNat 64 pv.phases.length]

def chRec (pv : ProofV) : List UInt8 := List.replicate 112 0 ++ prRec pv

def head (nT : ℕ) (iv : List UInt8) (kb : ℕ) (pi : List X86.Model.V) (pv : ProofV) : List UInt8 :=
  padZ 64 clB ++ padZ 32 piHdr ++ padZ 32 (piEl pi) ++ padZ 128 (wl [BitVec.ofNat 64 kb]) ++ padZ 256 (gRec nT iv) ++
    padZ 512 (chRec pv) ++ blocks 8 24 (hdr pv)

def strB (pv : ProofV) : List UInt8 :=
  blocks pv.stream.length 16 fun i => wl [(pv.stream.getD i (0, 0)).1, (pv.stream.getD i (0, 0)).2]

def pathsB (pv : ProofV) : List UInt8 := blocks 8 16384 fun k => blocks (phK pv k).length 56 (pathRec pv k)

def leavesB (pv : ProofV) : List UInt8 := blocks 8 262144 fun k => blocks 256 1024 fun j => wl (pthK pv k j).leaf

def sibsB (pv : ProofV) : List UInt8 :=
  blocks 8 524288 fun k => blocks 256 2048 fun j =>
    blocks (pthK pv k j).sibs.length 32 fun s => (pthK pv k j).sibs.getD s []

/-- **The layout** from `2 ^ 42`. -/
def lay (nT : ℕ) (iv : List UInt8) (kb : ℕ) (pi : List X86.Model.V) (pv : ProofV) : List UInt8 :=
  padZ 4096 (head nT iv kb pi pv) ++ padZ 131072 (strB pv) ++ pathsB pv ++ leavesB pv ++ sibsB pv

/-- **A proof the layout fits.** -/
structure Fits (pv : ProofV) : Prop where
  st : pv.stream.length ≤ 8192
  nph : pv.phases.length ≤ 8
  ph : ∀ k, (phK pv k).length ≤ 256
  leaf : ∀ k j, (pthK pv k j).leaf.length ≤ 128
  sibs : ∀ k j, (pthK pv k j).sibs.length ≤ 64
  sib : ∀ k j s, ((pthK pv k j).sibs.getD s []).length ≤ 32
  sib32 : ∀ k j s, s < (pthK pv k j).sibs.length → ((pthK pv k j).sibs.getD s []).length = 32
  idx : ∀ k j, (pthK pv k j).idx < 2 ^ 64

section
variable {pv : ProofV}

theorem hdr_len (pv : ProofV) (k : ℕ) : (hdr pv k).length ≤ 24 := by simp [hdr, wl_length]

theorem pathRec_len (pv : ProofV) (k j : ℕ) : (pathRec pv k j).length ≤ 56 := by simp [pathRec, wl_length]

theorem paths_len (hf : Fits pv) (k : ℕ) : (blocks (phK pv k).length 56 (pathRec pv k)).length ≤ 16384 := by
  rw [blocks_length (pathRec_len pv k)]
  have := hf.ph k
  omega

theorem leaf_len (hf : Fits pv) (k j : ℕ) : (wl (pthK pv k j).leaf).length ≤ 1024 := by
  rw [wl_length]
  have := hf.leaf k j
  omega

theorem leaves_len (hf : Fits pv) (k : ℕ) : (blocks 256 1024 fun j => wl (pthK pv k j).leaf).length ≤ 262144 := by
  rw [blocks_length (leaf_len hf k)]

theorem sib_len (hf : Fits pv) (k j : ℕ) :
    (blocks (pthK pv k j).sibs.length 32 fun s => (pthK pv k j).sibs.getD s []).length ≤ 2048 := by
  rw [blocks_length (hf.sib k j)]
  have := hf.sibs k j
  omega

theorem sibs_len (hf : Fits pv) (k : ℕ) :
    (blocks 256 2048 fun j => blocks (pthK pv k j).sibs.length 32 fun s => (pthK pv k j).sibs.getD s []).length ≤
      524288 := by
  rw [blocks_length (sib_len hf k)]

theorem piEl_len (pi : List X86.Model.V) : (piEl pi).length = 32 := by
  rw [piEl, blocks_length (fun _ => by simp [wl_length])]

theorem head_len (nT : ℕ) (iv : List UInt8) (kb : ℕ) (pi : List X86.Model.V) (pv : ProofV) (hiv : iv.length = 32) :
    (head nT iv kb pi pv).length = 1216 := by
  simp only [head, List.length_append]
  rw [padZ_length (by simp [clB, wl_length]), padZ_length (by simp [piHdr, wl_length]),
    padZ_length (by rw [piEl_len]), padZ_length (by simp [wl_length]), padZ_length (by simp [gRec, wl_length, hiv]),
    padZ_length (by simp [chRec, prRec, wl_length]), blocks_length (hdr_len pv)]

theorem strB_len (pv : ProofV) : (strB pv).length = 16 * pv.stream.length := by
  rw [strB, blocks_length (fun _ => by simp [wl_length])]
  ring

theorem lay_len (nT : ℕ) (iv : List UInt8) (kb : ℕ) (pi : List X86.Model.V) (hiv : iv.length = 32) (hf : Fits pv) :
    (lay nT iv kb pi pv).length = 6557696 := by
  have := hf.st
  simp only [lay, List.length_append]
  rw [padZ_length (by rw [head_len nT iv kb pi pv hiv]; omega), padZ_length (by rw [strB_len]; omega), pathsB,
    blocks_length (paths_len hf), leavesB, blocks_length (leaves_len hf), sibsB, blocks_length (sibs_len hf)]

end

/-- **The machine**: RDI at `2 ^ 42`, the image loaded over the bytes written there. -/
noncomputable def roomM (bs : List UInt8) : MachineData where
  regs := { rdi := UInt64.ofNat (2 ^ 42) }
  dmem := X86.Pilot.EndGate.imgW (X86.Pilot.EndGate.writeBytes ∅ (aN 0) bs)

theorem roomM_at {bs : List UInt8} (h : bs.length = 6557696) : BytesAt (roomM bs).dmem (aN 0) bs := by
  have h0 : (aN 0).toNat = 2 ^ 42 := aN_toNat (by decide)
  refine X86.Pilot.EndGate.BytesAt.imgW (X86.Pilot.EndGate.writeBytes_at _ _ _ (by omega)) (by omega) (by omega)

theorem roomM_rdi (bs : List UInt8) : X86.Pilot.NewCall0Model.clOf (roomM bs) = aN 0 := rfl

theorem hi_lo (x : X86.Model.V) : hi x ++ lo x = x := by
  ext i hi'
  rw [BitVec.getElem_append]
  split
  · rw [lo, BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega)]
    congr 1
    omega
  · rw [hi, BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega)]
    congr 1
    omega

end X86Bridge.Pin

end
