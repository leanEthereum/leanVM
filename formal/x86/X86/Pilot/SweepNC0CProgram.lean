module

public import X86.Pilot.SweepNC0SProgram
public import X86.Pilot.NewCall0CComp
public import X86.Pilot.NewCall0CSteps1
public import X86.Pilot.NewCall0CSteps2
public import X86.Pilot.NewCall0CSteps4
public import X86.Pilot.NewCall0CSteps5
public import X86.Pilot.NewCall0CSteps6
public import X86.Pilot.NewCall0CSteps8
public import X86.Pilot.NewCall0CSteps9
public import X86.Pilot.NewCall0CSteps11
public import X86.Pilot.NewCall0CSteps15
public import X86.Pilot.NewCall0CSteps26
public import X86.Pilot.NewCall0CSteps27
public import X86.Pilot.NewCall0CSteps30
public import X86.Pilot.NewCall0CSteps35
public import X86.Pilot.NewCall0CSteps36
public import X86.Pilot.NewCall0CSteps37
public import X86.Pilot.NewCall0CSteps38
public import X86.Pilot.NewCall0CSteps42
public import X86.Pilot.NewCall0CSteps44
public import X86.Pilot.SweepLO6Program
public import X86.Pilot.NewCall0XProgram19
public import X86.Pilot.SweepRScLvProgram
public import X86.Pilot.ToBytesInsert
public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram

/-!
# `__aggregate_with`'s witness task in the program, its three arms by steps

`newCall0XS` with the child branch from its steps (`NewCall0CComp.Steps`): every slot's meaning concrete,
`NewCall0XModel.RVg` of a child's replay and `gen_verify` (`NewCall0CModel.RVc`), a leanXMSS slot's and a leanSPHINCS
slot's hints, under `NewCall0XModel.Pg` of the child's precondition `NewCall0CCuts.PC` and the leanSPHINCS one's.
The child steps proved so far are discharged in the program (`NewCall0CProgram.steps_of`), the rest assumed
(`NewCall0CProgram.Rest`, `newCall0CRR`).
-/

namespace X86.Pilot

@[expose] public section

/-- `__aggregate_with`'s witness task (`New_call`): its contract at its address in the program, given the three
branches' steps. -/
theorem newCall0C [XHost] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hc : NewCall0CComp.Steps X86.Code.F.New_call.offset)
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset)
    (hs : NewCall0SComp.Steps X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg NewCall0CCuts.PC NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg NewCall0CModel.RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg NewCall0CModel.BLc NewCall0SModel.BLs)) :=
  newCall0XS h (NewCall0CComp.childOk_of hc) hx hs

/-- `newCall0C` with the leanSPHINCS steps discharged. -/
theorem newCall0CR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hc : NewCall0CComp.Steps X86.Code.F.New_call.offset)
    (hx : NewCall0XComp.Steps X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg NewCall0CCuts.PC NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg NewCall0CModel.RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg NewCall0CModel.BLc NewCall0SModel.BLs)) :=
  newCall0XSP h hlibc (NewCall0CComp.childOk_of hc) hx

end

namespace NewCall0CProgram

@[expose] public section

variable [XHost] [AllocModel]

/-- **The child steps not yet proved**, and `[&[Block]; 3]::map(layout)`'s contract with the registry kept
(`NewCall0CCuts.TmPostS`; `blocksMapLayout` gives `TryMap.Post` alone), which step 1946 uses. -/
structure Rest (k : Nat) : Prop where
  s42 : NewCall0CComp.S42 k
  tmLv : Spec (Host.addrOf X86.Code.F.Try_map.offset) TryMap.Pre NewCall0CCuts.TmPostS
  s1957 : NewCall0CComp.S1957 k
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
  s1969 : NewCall0CComp.S1969 k
  s1974 : NewCall0CComp.S1974 k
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

/-- **The child steps**: the proved ones in the program, the rest assumed. -/
theorem steps_of (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : ToBytes.LiveTop)
    (hr : Rest X86.Code.F.New_call.offset) :
    NewCall0CComp.Steps X86.Code.F.New_call.offset := by
  have hp := X86.Code.F.New_call.placed h
  have hns := Spec.at_entry (X86.Code.F.Next_scalar.placed h) X86.Code.F.Next_scalar.entry_at
    (NextScalar.nextScalarImg h)
  have hra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  have hsk := Spec.at_entry (X86.Code.F.Skip_scalars.placed h) X86.Code.F.Skip_scalars.entry_at
    (SkipScalars.skipScalarsImg h)
  have hgr := Spec.at_entry (X86.Code.F.Grind_check.placed h) X86.Code.F.Grind_check.entry_at
    (GrindCheck.grindCheck2Img h)
  have hss := Spec.at_entry (X86.Code.F.Skip_samples.placed h) X86.Code.F.Skip_samples.entry_at
    (SkipSamples.skipSamples2Img h)
  have hsm := Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at
    (SpongeSample.spongeSampleImg h)
  have hrs := Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck.placed h)
    X86.Code.F.Transcript_replay_sumcheck.entry_at (ReplaySc.replaySumcheckRVImg h hlibc)
  have hrsL := Spec.at_entry (X86.Code.F.Transcript_replay_sumcheck.placed h)
    X86.Code.F.Transcript_replay_sumcheck.entry_at
    ((replaySumcheckLv' h hlibc).pre fun _ hm => ReplaySc.PreImg.toOld hm)
  have hrk := Spec.at_entry (X86.Code.F.Keccak_replay_keccak.placed h) X86.Code.F.Keccak_replay_keccak.entry_at
    ((replayKeccakS h hlibc).pre fun _ hm => RVKc.PreImg.toOld hm)
  have hrw := Spec.at_entry (X86.Code.F.Whir_replay_whir.placed h) X86.Code.F.Whir_replay_whir.entry_at
    (replayWhirImg h hlibc)
  have hmv := Spec.at_entry (X86.Code.F.Memmove.placed h) X86.Code.F.Memmove.entry_at (memmove h)
  have hgo := Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at
    (GrowNN.growOne_12 h hlibc)
  have hrv := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  have htm := Spec.at_entry (X86.Code.F.Try_map.placed h) X86.Code.F.Try_map.entry_at hr.tmLv
  have hlo := Spec.at_entry (X86.Code.F.Layout_layout_of.placed h) X86.Code.F.Layout_layout_of.entry_at
    (layoutOf h hlibc)
  exact {
    s42 := hr.s42, s87 := NewCall0CSteps1.s87 hp, s97 := NewCall0CSteps2.s97 hp hns,
    s102 := NewCall0CSteps4.s102 hp hlibc.mallocOk, s1193 := NewCall0CSteps6.s1193 hp hlibc.free,
    s1218 := NewCall0CSteps8.s1218 hp hlibc.free hra, s1267 := NewCall0CSteps9.s1267 hp,
    s1296 := NewCall0CSteps11.s1296 hp hsk, s1323 := NewCall0CSteps12.s1323 hp hgr,
    s1553 := NewCall0CSteps12.s1553 hp hss, s1560 := NewCall0CSteps12.s1560 hp hns,
    s1563 := NewCall0CSteps13.s1563 hp, s1572 := NewCall0CSteps14.s1572 hp hgr,
    s1612 := NewCall0CSteps15.s1612 hp hss, s1649 := NewCall0CSteps15.s1649 hp hsk, s1652 := NewCall0CSteps16.s1652 hp,
    s1661 := NewCall0CSteps17.s1661 hp hsm, s1667 := NewCall0CSteps18.s1667 hp hrs,
    s1678 := NewCall0CSteps19.s1678 hp hsk, s1684 := NewCall0CSteps19.s1684 hp,
    s1694 := NewCall0CSteps20.s1694 hp hsm, s1697 := NewCall0CSteps26.s1697 hp hgo,
    s1703 := NewCall0CSteps22.s1703 hp, s1705 := NewCall0CSteps27.s1705 hp hmv htop,
    s1717 := NewCall0CSteps22.s1717 hp, s1719 := NewCall0CSteps25.s1719 hp,
    s1727 := NewCall0CSteps23.s1727 hp hlibc.free, s1731 := NewCall0CSteps24.s1731 hp hsk,
    s1743 := NewCall0CSteps28.s1743 hp hrs, s1754 := NewCall0CSteps29.s1754 hp hns,
    s1759 := NewCall0CSteps29.s1759 hp hsm, s1773 := NewCall0CSteps30.s1773 hp hrsL,
    s1788 := NewCall0CSteps32.s1788 hp, s1820 := NewCall0CSteps33.s1820 hp hsk, s1825 := NewCall0CSteps34.s1825 hp hsm,
    s1833 := NewCall0CSteps37.s1833 hp hrk, s1840 := NewCall0CSteps35.s1840 hp hgr,
    s1846 := NewCall0CSteps35.s1846 hp hss, s1852 := NewCall0CSteps35.s1852 hp hsm,
    s1854 := NewCall0CSteps36.s1854 hp hrw,
    s1858 := NewCall0CSteps38.s1858 hp hlibc.free, s1869 := NewCall0CSteps39.s1869 hp hra,
    s1897 := NewCall0CSteps40.s1897 hp hrv, s1901 := NewCall0CSteps40.s1901 hp hrv,
    s1911 := NewCall0CSteps41.s1911 hp, s1923 := NewCall0CSteps42.s1923 hp,
    s1932 := NewCall0CSteps43.s1932 hp hlo, s1946 := NewCall0CSteps44.s1946 hp htm,
    s1957 := hr.s1957, s2044 := hr.s2044, s2052 := NewCall0CSteps1.s2052 hp, s2058 := hr.s2058,
    s2086 := NewCall0CSteps1.s2086 hp, s2089 := hr.s2089, s2104 := hr.s2104, s2106 := hr.s2106,
    s2114 := NewCall0CSteps1.s2114 hp, s2122 := hr.s2122, s2125 := hr.s2125, s2138 := hr.s2138, s2148 := hr.s2148,
    s2166 := hr.s2166, s2192 := hr.s2192, s2218 := hr.s2218, s2224 := hr.s2224, s2228 := hr.s2228,
    s2234 := NewCall0CSteps1.s2234 hp, s2241 := hr.s2241, s2262 := hr.s2262, s2283 := hr.s2283, s2311 := hr.s2311,
    s2315 := hr.s2315, s2321 := hr.s2321, s2332 := hr.s2332, s2373 := hr.s2373, s2377 := hr.s2377, s2417 := hr.s2417,
    s2429 := hr.s2429, s2443 := hr.s2443, s2451 := hr.s2451, s2486 := hr.s2486, s2493 := hr.s2493, s2513 := hr.s2513,
    s2517 := hr.s2517, s2527 := hr.s2527, s2529 := hr.s2529, s2536 := hr.s2536, s2547 := hr.s2547, s2559 := hr.s2559,
    s2562 := hr.s2562, s2610 := hr.s2610, s2627 := hr.s2627, s2648 := hr.s2648, s2657 := hr.s2657, s2662 := hr.s2662,
    s2665 := hr.s2665, s2691 := hr.s2691, s2696 := hr.s2696, s2700 := hr.s2700, s2714 := hr.s2714, s2719 := hr.s2719,
    s1969 := hr.s1969, s1974 := hr.s1974, s1984 := hr.s1984, s1988 := hr.s1988, s1993 := hr.s1993, s1997 := hr.s1997,
    s2002 := hr.s2002, s2006 := hr.s2006, s2011 := hr.s2011, s2018 := hr.s2018, s2021 := hr.s2021, s2028 := hr.s2028,
    s1790 := NewCall0CSteps31.s1790 hp hlibc.free, s1798 := NewCall0CSteps30.s1798 hp,
    s1799 := NewCall0CSteps21.s1799 hp hlibc.free,
    s1804 := NewCall0CSteps21.s1804 hp hlibc.free, s1809 := NewCall0CSteps21.s1809 hp,
    s1615 := NewCall0CSteps9.s1615 hp hlibc.free, s1617 := NewCall0CSteps5.s1617 hp hlibc.free,
    s1620 := NewCall0CSteps5.s1620 hp }

end

end NewCall0CProgram

@[expose] public section

/-- **`__aggregate_with`'s witness task** with the leanXMSS and leanSPHINCS arms and the child steps proved so far
discharged: given the host facts (a nonempty registry, `NewCall0XChHmLab.Lab`, live blocks ending below `2 ^ 64`:
`Sd.TopOk`) and the child steps not yet proved (`NewCall0CProgram.Rest`). -/
theorem newCall0CRR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) (hL : NewCall0XChHmLab.Lab) (hsd : Sd.TopOk)
    (hc : NewCall0CProgram.Rest X86.Code.F.New_call.offset) :
    Spec (Host.addrOf X86.Code.F.New_call.offset)
      (fun m => NewCall0Model.Pre m ∧ NewCall0XModel.Pg NewCall0CCuts.PC NewCall0SModel.PS m)
      (NewCall0Model.Post (NewCall0XModel.RVg NewCall0CModel.RVc NewCall0SModel.RVs)
        (NewCall0XModel.BLg NewCall0CModel.BLc NewCall0SModel.BLs)) :=
  newCall0X19 h hlibc hsz hL hsd
    (NewCall0CComp.childOk_of (NewCall0CProgram.steps_of h hlibc (fun d q n hl _ => hsd d q n hl) hc))
    (NewCall0SComp.sphOk_of (NewCall0SProgram.steps_of h hlibc))

end

end X86.Pilot
