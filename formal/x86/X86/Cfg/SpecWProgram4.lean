module

public import X86.Cfg.SpecWProgram3
public import X86.Cfg.SpecWGrindTask2
public import X86.Cfg.SpecWProducts2
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWXmulXAt
public import X86.Cfg.SpecWXmulXAtF128

/-!
# The grind search's and `gkr::products`' pool tasks, the fold task's callees, every step's writes confined

`first_nonce` with its callees' confined contracts (`memset`, `memcpy`, `permute::<Avx2>`), and the grind search's
pool task with the concurrency layer's contract; `gkr::products`' pool task with `known`'s, `mul_unreduced`'s and
`reduce`'s confined contracts; the callees of `whir_lanes::Lanes::fold`'s pool task (`row` both, `x_at` both,
`mul_base_unreduced` with its frame).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- `keccak256::lanes::first_nonce`, confined to the stack below its return address. -/
theorem firstNonceW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Lanes_first_nonce_b25aaf49.offset) FirstNonce.Pre FirstNonce.Wt FirstNonce.Post :=
  FirstNonce.specW (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) (memsetW h) (memcpyW h)
    (SpecW.at_entry (X86.Code.F.Lanes_permute_a37c7c33.placed h) X86.Code.F.Lanes_permute_a37c7c33.entry_at (permuteAvx2W h))

/-- **The grind search's pool task** (`New_call_29`), confined to the range's slots and its frame, `block`'s and
`first_nonce`'s confined contracts discharged. -/
theorem grindTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_6d209e4f.offset) GrindTask.Pre GrindTask.Wt GrindTask.Post :=
  GrindTask.specW (X86.Code.F.New_call_6d209e4f.placed h)
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (blockW h))
    (SpecW.at_entry (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) X86.Code.F.Lanes_first_nonce_b25aaf49.entry_at (firstNonceW h))

theorem grindTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_6d209e4f.offset) GrindTask.Pre GrindTask.Wt
      GrindTask.Post :=
  (grindTaskW h).specG

/-- `gkr::known`, writing nothing. -/
theorem gkrKnownW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Gkr_known_f997f556.offset) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post :=
  GkrKnown.specW (X86.Code.F.Gkr_known_f997f556.placed h)

/-- **`gkr::products`' pool task** (`New_call_17`), confined to the range's outputs and its stack. -/
theorem productsTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_9e4341ad.offset) ProductsTask.Pre ProductsTask.Wt ProductsTask.Post :=
  ProductsTask.specW (X86.Code.F.New_call_9e4341ad.placed h)
    (SpecW.at_entry (X86.Code.F.Gkr_known_f997f556.placed h) X86.Code.F.Gkr_known_f997f556.entry_at (gkrKnownW h))
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h))

theorem productsTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_9e4341ad.offset) ProductsTask.Pre ProductsTask.Wt
      ProductsTask.Post :=
  (productsTaskW h).specG

/-- `whir_lanes::row::<F128>`, writing nothing. -/
theorem whirRowW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Whir_lanes_row_5dede984.offset) WhirRow.Pre WhirRow.Wt WhirRow.Post :=
  WhirRow.specW (X86.Code.F.Whir_lanes_row_5dede984.placed h)

/-- `whir_lanes::row` (8-byte elements), writing nothing. -/
theorem whirRow8W [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Whir_lanes_row_47b037e3.offset) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post :=
  WhirRow8.specW (X86.Code.F.Whir_lanes_row_47b037e3.placed h)

/-- `xmul::x_at::<F64>`, writing nothing. -/
theorem xmulXAtW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Xmul_x_at_940e32ff.offset) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post :=
  XmulXAt.specW (X86.Code.F.Xmul_x_at_940e32ff.placed h)

/-- `[u128; 2]::try_map` (`reduce`), confined to its output and its red zone. -/
theorem reduceMapW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Try_map_d5110cf3.offset) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post :=
  ReduceMap.specW (X86.Code.F.Try_map_d5110cf3.placed h)

/-- `xmul::x_at::<F128>`, confined to its frame below the return address, `try_map`'s confined contract
discharged. -/
theorem xmulXAtF128W [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Xmul_x_at_5fe99578.offset) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post :=
  XmulXAtF128.specW (X86.Code.F.Xmul_x_at_5fe99578.placed h)
    (SpecW.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMapW h))

/-- `F128x8::mul_base_unreduced` with its frame, confined to its output. -/
theorem mulBaseUnreducedSW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Mul_base_unreduced_c2f8be89.offset) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS :=
  MbuFrame.specW (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h)

end

end X86.Pilot.ProgramW
