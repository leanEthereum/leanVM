module

public import X86.Pilot.SweepPSProgram
public import X86.Pilot.SweepRP2Program
public import X86.Pilot.SweepRVProgram
public import X86.Pilot.ImageFacts2

/-!
# Program theorems with their tables from the loaded image (19)

Each `<Struct>Img` is the precondition with its constant tables dropped and `X86.Code.ImageLoaded` added; `toOld`
rebuilds the old one (bytes and words by `decide +kernel` against the image, alignments from `ImageFacts2.Aligned`).
Covers: `ReplaySc.Pre`, `DigH.Pre`, `GrindN.Pre`.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

section

variable [AllocModel]
variable [XHost]

/-- `Pre` with no table: `rcAt`, `rhoAt`, `piAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 1128 m
  al : (rspOf m).toNat % 16 = 8
  c1 : 1 ≤ cntOf m
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sM : Mapped m.dmem (selfOf m) 344
  sN : NoWrap (selfOf m) 344
  sW : Apart (selfOf m) 344 (W m) (stack + 1136)
  sG : Apart (selfOf m) 344 base size
  pM : Mapped m.dmem (prOf m) 24
  pN : NoWrap (prOf m) 24
  pS : Apart (prOf m) 24 (selfOf m) 344
  pW : Apart (prOf m) 24 (W m) (stack + 1136)
  pG : Apart (prOf m) 24 base size
  eM : ∀ i < lenN m, Mapped m.dmem (elemAt (baseOf m) i) 16
  eN : ∀ i < lenN m, NoWrap (elemAt (baseOf m) i) 16
  eS : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (selfOf m) 344
  eW : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (W m) (stack + 1136)
  eP : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (prOf m) 24
  eG : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 base size
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcW : Apart (tbl rcL) 192 (W m) (stack + 1136)
  rcS : Apart (tbl rcL) 192 (selfOf m) 344
  rcG : Apart (tbl rcL) 192 base size
  rhoNw : NoWrap (tbl rhoL) 100
  rhoW : Apart (tbl rhoL) 100 (W m) (stack + 1136)
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 344
  rhoG : Apart (tbl rhoL) 100 base size
  piNw : NoWrap (tbl piL) 200
  piW : Apart (tbl piL) 200 (W m) (stack + 1136)
  piS : Apart (tbl piL) 200 (selfOf m) 344
  piG : Apart (tbl piL) 200 base size
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  vM : vOf m ≠ 0 → Mapped m.dmem (vOf m) 24
  vN : vOf m ≠ 0 → NoWrap (vOf m) 24
  vG : vOf m ≠ 0 → Apart (vOf m) 24 base size
  vW : vOf m ≠ 0 → Apart (vOf m) 24 (W m) (stack + 1136)
  vS : vOf m ≠ 0 → Apart (vOf m) 24 (selfOf m) 344
  vP : vOf m ≠ 0 → Apart (vOf m) 24 (prOf m) 24
  vE : vOf m ≠ 0 → ∀ i < lenN m, Apart (vOf m) 24 (elemAt (baseOf m) i) 16
  vRc : vOf m ≠ 0 → Apart (vOf m) 24 (tbl rcL) 192
  vRho : vOf m ≠ 0 → Apart (vOf m) 24 (tbl rhoL) 100
  vPi : vOf m ≠ 0 → Apart (vOf m) 24 (tbl piL) 200
  vec : vOf m ≠ 0 → VecAt m.dmem (vOf m) 16
  bW : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W m) (stack + 1136)
  bS : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 344
  bP : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (prOf m) 24
  bE : vOf m ≠ 0 → capM m ≠ 0 → ∀ i < lenN m, Apart (ptrM m) (capM m * 16) (elemAt (baseOf m) i) 16
  bRc : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (tbl rcL) 192
  bRho : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (tbl rhoL) 100
  bPi : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (tbl piL) 200
  fit : vOf m ≠ 0 → 32 * (lenM m + rndOf m) + 64 ≤ 2 ^ 63 - 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  c1 := h.c1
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
  vM := h.vM
  vN := h.vN
  vG := h.vG
  vW := h.vW
  vS := h.vS
  vP := h.vP
  vE := h.vE
  vRc := h.vRc
  vRho := h.vRho
  vPi := h.vPi
  vec := h.vec
  bW := h.bW
  bS := h.bS
  bP := h.bP
  bE := h.bE
  bRc := h.bRc
  bRho := h.bRho
  bPi := h.bPi
  fit := h.fit

end

/-- **`transcriptReplaySumcheck`, its tables from the image**: under `PreImg`. -/
theorem transcriptReplaySumcheckImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transcript_replay_sumcheck.offset) ReplaySc.PreImg ReplaySc.Post :=
  (_root_.X86.Pilot.transcriptReplaySumcheck h hlibc).pre fun _ hm => hm.toOld

/-- **`replaySumcheckRV`, its tables from the image**: under `PreImg`. -/
theorem replaySumcheckRVImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transcript_replay_sumcheck.offset) ReplaySc.PreImg ReplaySc.Post :=
  (_root_.X86.Pilot.replaySumcheckRV h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.ReplaySc

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit

@[expose] public section

section

variable [AllocModel]
variable [XHost]

/-- `Pre` with no table: `mAt` from the loaded image. -/
structure PreImg (m : MachineData) : Prop where
  stk : Stk 312 m
  al : (rspOf m).toNat % 16 = 8
  s1 : 1 ≤ szOf m
  l1 : 1 ≤ lenOf m
  cM : Mapped m.dmem (cwOf m) (lenOf m)
  cN : NoWrap (cwOf m) (lenOf m)
  cW : Apart (cwOf m) (lenOf m) (W m) (stack + 320)
  cG : Apart (cwOf m) (lenOf m) base size
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 320)
  oG : Apart (outOf m) 24 base size
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W m) (stack + 320)
  hW : Apart GPow.hiT 524288 (W m) (stack + 320)
  mW : Apart GPow.mT 8 (W m) (stack + 320)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  fit : 32 * nG m + 64 ≤ 2 ^ 63 - 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {m : MachineData} (h : PreImg m) : Pre m where
  stk := h.stk
  al := h.al
  s1 := h.s1
  l1 := h.l1
  cM := h.cM
  cN := h.cN
  cW := h.cW
  cG := h.cG
  oM := h.oM
  oN := h.oN
  oW := h.oW
  oG := h.oG
  lMap := h.lMap
  lNw := h.lNw
  hMap := h.hMap
  hNw := h.hNw
  mAt := Loaded.bytesAt h.img (by decide +kernel)
  mNw := h.mNw
  lh := h.lh
  lW := h.lW
  hW := h.hW
  mW := h.mW
  lG := h.lG
  hG := h.hG
  mG := h.mG
  fit := h.fit

end

/-- **`hintsDigitHints`, its tables from the image**: under `PreImg`. -/
theorem hintsDigitHintsImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Hints_digit_hints.offset) DigH.PreImg DigH.Post :=
  (_root_.X86.Pilot.hintsDigitHints h hlibc).pre fun _ hm => hm.toOld

end

end X86.Pilot.DigH

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit X86.Model.Keccak
  X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.AddScalar (selfOf vOf lenM capM ptrM blkM xsOf)

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre` with no table: `rcAt` from the loaded image. -/
structure PreImg (K : Nat) (m : MachineData) : Prop where
  bits0 : 0 < bitsOf m
  bits : bitsOf m < 64
  kG : 216 ≤ K
  stk : Stk (K + 32) m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (tIn m).n ≤ 4
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W (K + 32) m) (stack + K + 40)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W (K + 32) m) (stack + K + 40)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 232
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcW : Apart (tbl rcL) 192 (W (K + 32) m) (stack + K + 40)
  fit : lenM m = capM m → ncap 16 (capM m) * 16 ≤ 2 ^ 63 - 8
  img : X86.Code.ImageLoaded m

theorem PreImg.toOld {K : Nat} {m : MachineData} (h : PreImg K m) : Pre K m where
  bits0 := h.bits0
  bits := h.bits
  kG := h.kG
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
  fit := h.fit

end

/-- **`proverGrindN`, its tables from the image**: under `PreImg`. -/
theorem proverGrindNImg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K : Nat}
    (hgf : Spec (Labels.label GrindN.gfL) (GrindN.GFPre K) (GrindN.GFPost K)) :
    Spec (Host.addrOf X86.Code.F.Grind.offset) (GrindN.PreImg K) (GrindN.Post K) :=
  (_root_.X86.Pilot.proverGrindN h hlibc hgf).pre fun _ hm => hm.toOld

end

end X86.Pilot.GrindN
