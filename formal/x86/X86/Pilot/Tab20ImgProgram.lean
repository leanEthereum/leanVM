module

public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepRVProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (20)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `AddScalars.Pre`, `RoundPoly.Pre`, `RVKc.Pre`.
-/

namespace X86.Pilot.AddScalars

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section

variable [AllocModel] [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 416 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (t0 m).n ≤ 4
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W 416 m) (stack + 424)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W 416 m) (stack + 424)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 256
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 256
  rcW : Apart (tbl rcL) 192 (W 416 m) (stack + 424)
  rcG : Apart (tbl rcL) 192 base size
  rcB : capM m ≠ 0 → Apart (tbl rcL) 192 (ptrM m) (capM m * 16)
  xM : Mapped m.dmem (xsP m) (16 * nOf m)
  xN : NoWrap (xsP m) (16 * nOf m)
  xS : Apart (xsP m) (16 * nOf m) (selfOf m) 256
  xW : Apart (xsP m) (16 * nOf m) (W 416 m) (stack + 424)
  xG : Apart (xsP m) (16 * nOf m) base size
  xB : capM m ≠ 0 → Apart (xsP m) (16 * nOf m) (ptrM m) (capM m * 16)
  fit : lenM m + nOf m < 2 ^ 58
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  ground := h.ground
  n4 := h.n4
  sM := h.sM
  sN := h.sN
  sG := h.sG
  sW := h.sW
  vec := h.vec
  bW := h.bW
  bS := h.bS
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcS := h.rcS
  rcW := h.rcW
  rcG := h.rcG
  rcB := h.rcB
  xM := h.xM
  xN := h.xN
  xS := h.xS
  xW := h.xW
  xG := h.xG
  xB := h.xB
  fit := h.fit

end

/-- **`proverAddScalars`, its tables from the image**: under `PreImg`. -/
theorem proverAddScalarsImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_scalars_7c6020c4.offset) AddScalars.PreImg AddScalars.Post :=
  (_root_.X86.Pilot.proverAddScalars h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.AddScalars

namespace X86.Pilot.RoundPoly

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section

variable [AllocModel] [XHostV]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 648 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (t0 m).n ≤ 4
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W 648 m) (stack + 656)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W 648 m) (stack + 656)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 256
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 256
  rcW : Apart (tbl rcL) 192 (W 648 m) (stack + 656)
  rcG : Apart (tbl rcL) 192 base size
  rcB : capM m ≠ 0 → Apart (tbl rcL) 192 (ptrM m) (capM m * 16)
  xM : Mapped m.dmem (xsP m) (16 * nOf m)
  xN : NoWrap (xsP m) (16 * nOf m)
  xS : Apart (xsP m) (16 * nOf m) (selfOf m) 256
  xW : Apart (xsP m) (16 * nOf m) (W 648 m) (stack + 656)
  xG : Apart (xsP m) (16 * nOf m) base size
  xB : capM m ≠ 0 → Apart (xsP m) (16 * nOf m) (ptrM m) (capM m * 16)
  fit : lenM m + nOf m < 2 ^ 58
  eq1 : eqOf m ≤ 1
  n1 : 0 < nOf m
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  ground := h.ground
  n4 := h.n4
  sM := h.sM
  sN := h.sN
  sG := h.sG
  sW := h.sW
  vec := h.vec
  bW := h.bW
  bS := h.bS
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcS := h.rcS
  rcW := h.rcW
  rcG := h.rcG
  rcB := h.rcB
  xM := h.xM
  xN := h.xN
  xS := h.xS
  xW := h.xW
  xG := h.xG
  xB := h.xB
  fit := h.fit
  eq1 := h.eq1
  n1 := h.n1

end

/-- **`proverAddRoundPoly`, its tables from the image**: under `PreImg`. -/
theorem proverAddRoundPolyImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_round_poly_7884dce4.offset) RoundPoly.PreImg RoundPoly.Post :=
  (_root_.X86.Pilot.proverAddRoundPoly h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.RoundPoly

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)

@[expose] public section

section

variable [AllocModel]
variable [XHostV]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 1208 m
  al : (rspOf m).toNat % 16 = 8
  dep : depOf m ≠ 0
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sM : Mapped m.dmem (selfOf m) 360
  sN : NoWrap (selfOf m) 360
  sW : Apart (selfOf m) 360 (W m) (stack + 1216)
  sG : Apart (selfOf m) 360 base size
  pM : Mapped m.dmem (prOf m) 24
  pN : NoWrap (prOf m) 24
  pS : Apart (prOf m) 24 (selfOf m) 360
  pW : Apart (prOf m) 24 (W m) (stack + 1216)
  pG : Apart (prOf m) 24 base size
  eM : ∀ i < lenN m, Mapped m.dmem (elemAt (baseOf m) i) 16
  eN : ∀ i < lenN m, NoWrap (elemAt (baseOf m) i) 16
  eS : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (selfOf m) 360
  eW : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (W m) (stack + 1216)
  eP : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (prOf m) 24
  eG : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 base size
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcW : Apart (tbl rcL) 192 (W m) (stack + 1216)
  rcS : Apart (tbl rcL) 192 (selfOf m) 360
  rcG : Apart (tbl rcL) 192 base size
  rhoNw : NoWrap (tbl rhoL) 100
  rhoW : Apart (tbl rhoL) 100 (W m) (stack + 1216)
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 360
  rhoG : Apart (tbl rhoL) 100 base size
  piNw : NoWrap (tbl piL) 200
  piW : Apart (tbl piL) 200 (W m) (stack + 1216)
  piS : Apart (tbl piL) 200 (selfOf m) 360
  piG : Apart (tbl piL) 200 base size
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  dep := h.dep
  ground := h.ground
  n4 := h.n4
  sM := h.sM
  sN := h.sN
  sW := h.sW
  sG := h.sG
  pM := h.pM
  pN := h.pN
  pS := h.pS
  pW := h.pW
  pG := h.pG
  eM := h.eM
  eN := h.eN
  eS := h.eS
  eW := h.eW
  eP := h.eP
  eG := h.eG
  rcAt := Loaded.bytesAt h.img (by decide +kernel)
  rcNw := h.rcNw
  rcLo := h.rcLo
  rcW := h.rcW
  rcS := h.rcS
  rcG := h.rcG
  rhoAt := Loaded.bytesAt h.img (by decide +kernel)
  rhoNw := h.rhoNw
  rhoW := h.rhoW
  rhoS := h.rhoS
  rhoG := h.rhoG
  piAt := Loaded.bytesAt h.img (by decide +kernel)
  piNw := h.piNw
  piW := h.piW
  piS := h.piS
  piG := h.piG
  rhoPi := h.rhoPi

end

/-- **`replayKeccak`, its tables from the image**: under `PreImg`. -/
theorem replayKeccakImg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Keccak_replay_keccak_72c08093.offset) RVKc.PreImg RVKc.Post :=
  (_root_.X86.Pilot.replayKeccak h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.RVKc
