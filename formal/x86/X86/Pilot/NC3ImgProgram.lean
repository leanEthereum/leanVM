module

public import X86.Pilot.SweepNC3Program2
public import X86.Pilot.ImageFacts2

/-!
# `product::polynomial`'s pool task in the program, its tables from the loaded image

`polynomialTaskImg`: `polynomialTask'` under `NC3BPI`, the body's precondition with no table: `embed_run`'s,
`transpose_bytes`' and `transpose_bits`' bytes come from `X86.Code.ImageLoaded`, their alignments from
`ImageFacts2.Aligned`.
-/

namespace X86.Pilot.NC3Img

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3Kit
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS93Defs X86.Pilot.NC3BodyS168Defs X86.Pilot.NC3Entry
open X86.Pilot.NC3BodyS298Defs

@[expose] public section

variable [AllocModel] [XHost]

/-- `NC3BodyS168Defs.B168` but `embed_run`'s tables and the alignments. -/
structure B168I (m : MachineData) : Prop where
  tR : ∀ e ∈ EmbedRun.allTabs, Rd m e.1 e.2
  tAp : EmbedRun.allTabs.Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2
  c3 : Rd m t3 32
  c5 : Rd m t5 16
  c6 : Rd m t6 16
  c7 : Rd m t7 8
  a35 : Apart t3 32 t5 16
  a36 : Apart t3 32 t6 16
  a37 : Apart t3 32 t7 8
  a56 : Apart t5 16 t6 16
  a57 : Apart t5 16 t7 8
  a67 : Apart t6 16 t7 8
  tp : ∀ i j, sOf m ≤ i → i < eOf m → loN m i ≤ j → j < hiN m i → T168 m j

theorem B168I.toOld {m : MachineData} (h : B168I m) (himg : X86.Code.ImageLoaded m) (hal : ImageFacts2.Aligned) :
    NC3BodyS168Defs.B168 m where
  tAt := ImageFacts.embedRun_t0 himg
  tabAt := ImageFacts2.embedRun_tabs himg
  tR := h.tR
  tAp := h.tAp
  al0 := hal.t0
  al15 := hal.tab14
  al16 := hal.tab15
  c3 := h.c3
  c5 := h.c5
  c6 := h.c6
  c7 := h.c7
  a35 := h.a35
  a36 := h.a36
  a37 := h.a37
  a56 := h.a56
  a57 := h.a57
  a67 := h.a67
  al3 := hal.t3
  tp := h.tp

/-- `NC3BodyS298Defs.BPS298` but `transpose_bytes`' tables and alignment. -/
structure BPS298I (m : MachineData) : Prop where
  clo : RO m (fcP m) 32
  tks : RO m (tkP m) (16 * (tkN m).toNat)
  tC : Apart (tkP m) (16 * (tkN m).toNat) (fcP m) 32
  tLen : ∀ i, sOf m ≤ i → i < eOf m → hiN m i ≤ (tkN m).toNat
  mPos : 0 < (mN m).toNat
  mLe : (mN m).toNat ≤ 200
  maps : RO m (mpP m) (128 * (mN m).toNat)
  t1 : RO m TransposeBytes.T1 32
  t2 : RO m TransposeBytes.T2 8
  t12 : Apart TransposeBytes.T1 32 TransposeBytes.T2 8

theorem BPS298I.toOld {m : MachineData} (h : BPS298I m) (himg : X86.Code.ImageLoaded m) (hal : ImageFacts2.Aligned) :
    NC3BodyS298Defs.BPS298 m where
  clo := h.clo
  tks := h.tks
  tC := h.tC
  tLen := h.tLen
  mPos := h.mPos
  mLe := h.mLe
  maps := h.maps
  t1 := h.t1
  t1At := (ImageFacts2.transposeBytes_tables himg).1
  t1Al := hal.tr1
  t2 := h.t2
  t2At := (ImageFacts2.transposeBytes_tables himg).2
  t12 := h.t12

/-- The fold's body's precondition with no table: `NC3BP` but `Tab` and the tables' fields, and the loaded image. -/
def NC3BPI (m : MachineData) : Prop := B93 m ∧ B168I m ∧ BPS298I m ∧ X86.Code.ImageLoaded m

theorem NC3BPI.toOld {m : MachineData} (h : NC3BPI m) (hal : ImageFacts2.Aligned) : NC3BP m :=
  ⟨h.1, h.2.1.toOld h.2.2.2 hal, h.2.2.1.toOld h.2.2.2 hal, ImageFacts2.nc3_tab h.2.2.2⟩

/-- **`product::polynomial`'s pool task, its tables from the image**: `polynomialTask'` under `NC3BPI`. -/
theorem polynomialTaskImg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (hal : ImageFacts2.Aligned) :
    Spec (Host.addrOf X86.Code.F.New_call_3.offset) (fun m => NC3Model.Pre m ∧ NC3BPI m)
      (NC3Model.Post NC3BodyModel.cF) :=
  (polynomialTask' h hlibc).pre fun _ hm => ⟨hm.1, hm.2.toOld hal⟩

end

end X86.Pilot.NC3Img
