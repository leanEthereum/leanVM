module

public import X86.Pilot.SweepNC0SProgram
public import X86.Pilot.NewCall0CComp
public import X86.Pilot.NewCall0CKit
public import X86.Pilot.NewCall0CSteps
public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0WBase
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Sym
public import X86.Pilot.NewCall0CNs
public import X86.Pilot.NewCall0CFc
public import X86.Pilot.NewCall0CRpl
public import X86.Pilot.NewCall0W4
public import X86.Pilot.NewCall0CRa
public import X86.Pilot.NewCall0CKit2
public import X86.Pilot.NewCall0CHsE
public import X86.Pilot.NewCall0CW1296
public import X86.Pilot.NewCall0CSk
public import X86.Pilot.NewCall0CSs
public import X86.Pilot.NewCall0CHb
public import X86.Pilot.NewCall0CW1563
public import X86.Pilot.NewCall0CBdE
public import X86.Pilot.NewCall0XChSe
public import X86.Pilot.NewCall0CW1572
public import X86.Pilot.NewCall0CLyK
public import X86.Pilot.NewCall0CSm
public import X86.Pilot.NewCall0CRs
public import X86.Pilot.PushSiteKit
public import X86.Pilot.GrowOne
public import X86.Code.F.Grow_one_24935e26
public import X86.Pilot.Memmove
public import X86.Pilot.NewCall0CBt
public import X86.Pilot.NewCall0CRs0
public import X86.Pilot.NewCall0CTqK
public import X86.Pilot.NewCall0CRw
public import X86.Pilot.NewCall0CRk
public import X86.Pilot.NewCall0CRv
public import X86.Pilot.Tab17ImgProgram
public import X86.Pilot.LayoutOfDefs
public import X86.Pilot.NewCall0XChHmLab
public import X86.Pilot.NewCall0CLoTm
public import X86.Pilot.NewCall0CSd3
public import X86.Pilot.NewCall0XProgram1
public import X86.Pilot.NewCall0XKit5
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0W5
public import X86.Pilot.NewCall0XKit7
public import X86.Pilot.SweepSTLvProgram
public import X86.Pilot.NewCall0XKit9
public import X86.Code.F.Hints_digit_hints_05ea7afd
public import X86.Pilot.SweepPSProgram
public import X86.Pilot.NewCall0XKit2
public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.NewCall0XCopy
public import X86.Pilot.NewCall0XKit11
public import X86.Code.F.Hash_th_f3ef5305
public import X86.Pilot.NewCall0XKit12
public import X86.Code.F.Wots_codeword_4f51722f
public import X86.Pilot.NewCall0XKit13
public import X86.Pilot.NewCall0XKit14
public import X86.Pilot.NewCall0XKit15
public import X86.Pilot.NewCall0XCopy2
public import X86.Pilot.NewCall0XW1367
public import X86.Pilot.NewCall0XKit17
public import X86.Pilot.NewCall0XKit18
public import X86.Pilot.NewCall0XKit19
public import X86.Pilot.DropCall3Program
public import X86.Pilot.NewCall0XKit21
public import X86.Pilot.DRdFoldKit2
public import X86.Pilot.NewCall0XKit22
public import X86.Pilot.BitsBaseKit
public import X86.Pilot.NewCall0XChComp
public import X86.Pilot.NewCall0XChKit
public import X86.Pilot.NewCall0XChKit2
public import X86.Pilot.NewCall0XChKit4
public import X86.Pilot.NewCall0XChLen
public import X86.Pilot.NewCall0XChTac
public import X86.Pilot.NewCall0XChKit5
public import X86.Pilot.NewCall0XChKit6
public import X86.Pilot.NewCall0XChAl2
public import X86.Pilot.NewCall0XChGa
public import X86.Pilot.SpecExtendLvProgram
public import X86.Pilot.NewCall0XChHm
public import X86.Pilot.SdTail
public import X86.Pilot.ToBytesInsGrow
public import X86.Pilot.NewCall0CSteps4
public import X86.Pilot.SweepLO6Program
public import X86.Pilot.SweepRScLvProgram
public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.TryMapLvProgram

/-!
# `__aggregate_with`'s witness task in the program, its three arms by steps

`newCall0XS` with the child branch from its steps (`NewCall0CComp.Steps`): every slot's meaning concrete,
`NewCall0XModel.RVg` of a child's replay and `gen_verify` (`NewCall0CModel.RVc`), a leanXMSS slot's and a leanSPHINCS
slot's hints, under `NewCall0XModel.Pg` of the child's precondition `NewCall0CCuts.PC` and the leanSPHINCS one's.
`newCall0C` and `newCall0CR` take the whole child branch's steps as a hypothesis (`hc : NewCall0CComp.Steps`): the
step proofs were retired with the switch to the verification-stabilized binary (`NewCall0CProgram.Rest` lists the
steps not proved before it), as are the other arms' steps (`hx`, `hs`) and the old composition's statement
(`hNewCall0XS`, `hNewCall0XSP`), all hypotheses.
-/

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the three
branches' steps. -/
theorem newCall0C [XHostV] [AllocModel] (_h : Host.prog = X86.Code.prog)
    (hc : NewCall0CComp.Steps X86.Code.F.New_call_8b9d0ddb.offset)
    (hx : NewCall0XComp.Steps X86.Code.F.New_call_8b9d0ddb.offset)
    (hs : NewCall0SComp.Steps X86.Code.F.New_call_8b9d0ddb.offset)
    (hNewCall0XS : ∀ {Pc : MachineData → Prop} {RVc : NewCall0Model.SlotV} {BLc : NewCall0Model.SlotB} (_ : NewCall0Model.ChildOk X86.Code.F.New_call_8b9d0ddb.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS) (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs)) (_ : NewCall0XComp.Steps X86.Code.F.New_call_8b9d0ddb.offset) (_ : NewCall0SComp.Steps X86.Code.F.New_call_8b9d0ddb.offset), Spec (Host.addrOf X86.Code.F.New_call_8b9d0ddb.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc NewCall0SModel.PS m) (NewCall0Model.Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))) :
    Spec (Host.addrOf X86.Code.F.New_call_8b9d0ddb.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg NewCall0CCuts.PC NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg NewCall0CModel.RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg NewCall0CModel.BLc NewCall0SModel.BLs)) :=
  hNewCall0XS (NewCall0CComp.childOk_of hc) hx hs

/-- `newCall0C` with the leanSPHINCS steps discharged. -/
theorem newCall0CR [XHostV] [AllocModel] (_h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hc : NewCall0CComp.Steps X86.Code.F.New_call_8b9d0ddb.offset)
    (hx : NewCall0XComp.Steps X86.Code.F.New_call_8b9d0ddb.offset)
    (hNewCall0XSP : ∀ (_ : Alloc.Libc) {Pc : MachineData → Prop} {RVc : NewCall0Model.SlotV} {BLc : NewCall0Model.SlotB} (_ : NewCall0Model.ChildOk X86.Code.F.New_call_8b9d0ddb.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS) (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs)) (_ : NewCall0XComp.Steps X86.Code.F.New_call_8b9d0ddb.offset), Spec (Host.addrOf X86.Code.F.New_call_8b9d0ddb.offset) (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg Pc NewCall0SModel.PS m) (NewCall0Model.Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))) :
    Spec (Host.addrOf X86.Code.F.New_call_8b9d0ddb.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg NewCall0CCuts.PC NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg NewCall0CModel.RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg NewCall0CModel.BLc NewCall0SModel.BLs)) :=
  hNewCall0XSP hlibc (NewCall0CComp.childOk_of hc) hx

end

namespace NewCall0CProgram

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The child steps not yet proved.** -/
structure Rest (k : Nat) : Prop where
  s42 : NewCall0CComp.S42 k
  s2044 : NewCall0CComp.S2044 k
  s2058 : NewCall0CComp.S2058 k
  s2089 : NewCall0CComp.S2089 k
  s2104 : NewCall0CComp.S2104 k
  s2106 : NewCall0CComp.S2106 k
  s2122 : NewCall0CComp.S2122 k
  s2125 : NewCall0CComp.S2125 k
  s2138 : NewCall0CComp.S2138 k
  s2148 : NewCall0CComp.S2148 k
  s2166 : NewCall0CComp.S2166 k
  s2192 : NewCall0CComp.S2192 k
  s2218 : NewCall0CComp.S2218 k
  s2224 : NewCall0CComp.S2224 k
  s2228 : NewCall0CComp.S2228 k
  s2241 : NewCall0CComp.S2241 k
  s2262 : NewCall0CComp.S2262 k
  s2283 : NewCall0CComp.S2283 k
  s2311 : NewCall0CComp.S2311 k
  s2315 : NewCall0CComp.S2315 k
  s2321 : NewCall0CComp.S2321 k
  s2332 : NewCall0CComp.S2332 k
  s2373 : NewCall0CComp.S2373 k
  s2377 : NewCall0CComp.S2377 k
  s2417 : NewCall0CComp.S2417 k
  s2429 : NewCall0CComp.S2429 k
  s2443 : NewCall0CComp.S2443 k
  s2451 : NewCall0CComp.S2451 k
  s2486 : NewCall0CComp.S2486 k
  s2493 : NewCall0CComp.S2493 k
  s2513 : NewCall0CComp.S2513 k
  s2517 : NewCall0CComp.S2517 k
  s2527 : NewCall0CComp.S2527 k
  s2529 : NewCall0CComp.S2529 k
  s2536 : NewCall0CComp.S2536 k
  s2547 : NewCall0CComp.S2547 k
  s2559 : NewCall0CComp.S2559 k
  s2562 : NewCall0CComp.S2562 k
  s2610 : NewCall0CComp.S2610 k
  s2627 : NewCall0CComp.S2627 k
  s2648 : NewCall0CComp.S2648 k
  s2657 : NewCall0CComp.S2657 k
  s2662 : NewCall0CComp.S2662 k
  s2665 : NewCall0CComp.S2665 k
  s2691 : NewCall0CComp.S2691 k
  s2696 : NewCall0CComp.S2696 k
  s2700 : NewCall0CComp.S2700 k
  s2714 : NewCall0CComp.S2714 k
  s2719 : NewCall0CComp.S2719 k
  s1980 : NewCall0CComp.S1980 k
  s1984 : NewCall0CComp.S1984 k
  s1988 : NewCall0CComp.S1988 k
  s1993 : NewCall0CComp.S1993 k
  s1997 : NewCall0CComp.S1997 k
  s2002 : NewCall0CComp.S2002 k
  s2006 : NewCall0CComp.S2006 k
  s2011 : NewCall0CComp.S2011 k
  s2018 : NewCall0CComp.S2018 k
  s2021 : NewCall0CComp.S2021 k
  s2028 : NewCall0CComp.S2028 k

end

end NewCall0CProgram

@[expose] public section

end

end X86.Pilot
