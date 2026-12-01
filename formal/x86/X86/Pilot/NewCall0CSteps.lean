module

public import X86.Pilot.NewCall0CCutsG

/-!
# `New_call`: a child slot's steps

One Prop per walk start (`S<n>`, from the cut `X<n>` to the cuts its walk's leaves reach, each call returned), and
`S42` from the head to `Sponge::new`'s return. `Pt` the cuts, `rk` their rank: the cuts in program order with
each loop's body repeated `2 ^ 64` times, so a step raises it. Written by `scratchpad/nc0c/gen.py`.
-/

namespace X86.Pilot.NewCall0CComp

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0CCuts

@[expose] public section

/-- A cut of the branch and its indices. -/
inductive Pt where
  | p87
  | p97 (j : Nat)
  | p102 (j : Nat)
  | p1193
  | p1218 (c : Nat)
  | p1267
  | p1296 (c : Nat)
  | p1323
  | p1553
  | p1560
  | p1563
  | p1572 (c : Nat)
  | p1612
  | p1649
  | p1652
  | p1661 (t : Nat)
  | p1667 (t : Nat)
  | p1678 (t : Nat)
  | p1684 (t : Nat)
  | p1694 (t : Nat) (s : Nat)
  | p1697 (t : Nat) (s : Nat)
  | p1703 (t : Nat) (s : Nat)
  | p1705 (t : Nat) (s : Nat)
  | p1717 (t : Nat) (s : Nat)
  | p1719 (t : Nat) (s : Nat)
  | p1727 (t : Nat)
  | p1731 (t : Nat)
  | p1743
  | p1754
  | p1759
  | p1773
  | p1788
  | p1820 (w : Nat)
  | p1825 (w : Nat)
  | p1833
  | p1840
  | p1846
  | p1852
  | p1854
  | p1858
  | p1869
  | p1897
  | p1901
  | p1911
  | p1923 (j : Nat)
  | p1932
  | p1946
  | p1957
  | p2044
  | p2052
  | p2058 (j : Nat)
  | p2086
  | p2089 (j : Nat)
  | p2104
  | p2106
  | p2114
  | p2122 (j : Nat)
  | p2125 (j : Nat)
  | p2138
  | p2148
  | p2166 (j : Nat)
  | p2192 (j : Nat)
  | p2218
  | p2224
  | p2228
  | p2234
  | p2241 (s : Nat)
  | p2262 (s : Nat) (b : Nat)
  | p2283 (s : Nat) (b : Nat)
  | p2311
  | p2315
  | p2321
  | p2332 (l : Nat)
  | p2373 (l : Nat)
  | p2377 (l : Nat)
  | p2417 (l : Nat) (o : Nat)
  | p2429 (l : Nat) (o : Nat)
  | p2443 (l : Nat) (o : Nat)
  | p2451 (l : Nat) (o : Nat) (c : Nat)
  | p2486 (l : Nat) (o : Nat)
  | p2493 (l : Nat) (o : Nat)
  | p2513 (l : Nat) (o : Nat)
  | p2517 (l : Nat) (o : Nat) (c : Nat)
  | p2527 (l : Nat) (o : Nat)
  | p2529 (l : Nat) (o : Nat)
  | p2536 (l : Nat) (o : Nat)
  | p2547 (l : Nat) (o : Nat) (q : Nat)
  | p2559 (l : Nat) (o : Nat) (q : Nat)
  | p2562 (l : Nat) (o : Nat) (q : Nat)
  | p2610 (l : Nat) (o : Nat) (q : Nat)
  | p2627 (l : Nat) (o : Nat)
  | p2648 (l : Nat)
  | p2657 (l : Nat) (c : Nat)
  | p2662 (l : Nat) (c : Nat)
  | p2665 (l : Nat) (c : Nat)
  | p2691 (l : Nat)
  | p2696 (l : Nat)
  | p2700 (l : Nat)
  | p2714 (j : Nat)
  | p2719 (j : Nat)
  | p1969 (j : Nat)
  | p1974 (j : Nat)
  | p1980
  | p1984
  | p1988
  | p1993
  | p1997
  | p2002
  | p2006
  | p2011
  | p2018
  | p2021
  | p2028
  | p1790
  | p1798
  | p1799
  | p1804
  | p1809
  | p1615
  | p1617
  | p1620

/-- The rank's bound. -/
def bnd : Nat := 37662610412320084590160666244585706229935295233210045169726

/-- A cut's rank. -/
def rk : Pt → Nat
  | .p87 => 0
  | .p97 j => 1 + j * 2
  | .p102 j => 2 + j * 2
  | .p1193 => 36893488147419103233
  | .p1218 c => 36893488147419103234 + c * 1
  | .p1267 => 55340232221128654850
  | .p1296 c => 55340232221128654851 + c * 1
  | .p1323 => 73786976294838206467
  | .p1553 => 73786976294838206468
  | .p1560 => 73786976294838206469
  | .p1563 => 73786976294838206470
  | .p1572 c => 73786976294838206471 + c * 1
  | .p1612 => 92233720368547758087
  | .p1649 => 92233720368547758088
  | .p1652 => 92233720368547758089
  | .p1661 t => 92233720368547758090 + t * 110680464442257309702
  | .p1667 t => 92233720368547758091 + t * 110680464442257309702
  | .p1678 t => 92233720368547758092 + t * 110680464442257309702
  | .p1684 t => 92233720368547758093 + t * 110680464442257309702
  | .p1694 t s => 92233720368547758094 + t * 110680464442257309702 + s * 6
  | .p1697 t s => 92233720368547758095 + t * 110680464442257309702 + s * 6
  | .p1703 t s => 92233720368547758096 + t * 110680464442257309702 + s * 6
  | .p1705 t s => 92233720368547758097 + t * 110680464442257309702 + s * 6
  | .p1717 t s => 92233720368547758098 + t * 110680464442257309702 + s * 6
  | .p1719 t s => 92233720368547758099 + t * 110680464442257309702 + s * 6
  | .p1727 t => 202914184810805067790 + t * 110680464442257309702
  | .p1731 t => 202914184810805067791 + t * 110680464442257309702
  | .p1743 => 2041694201525630780983161829401414336522
  | .p1754 => 2041694201525630780983161829401414336523
  | .p1759 => 2041694201525630780983161829401414336524
  | .p1773 => 2041694201525630780983161829401414336525
  | .p1788 => 2041694201525630780983161829401414336526
  | .p1820 w => 2041694201525630780983161829401414336527 + w * 2
  | .p1825 w => 2041694201525630780983161829401414336528 + w * 2
  | .p1833 => 2041694201525630781020055317548833439759
  | .p1840 => 2041694201525630781020055317548833439760
  | .p1846 => 2041694201525630781020055317548833439761
  | .p1852 => 2041694201525630781020055317548833439762
  | .p1854 => 2041694201525630781020055317548833439763
  | .p1858 => 2041694201525630781020055317548833439764
  | .p1869 => 2041694201525630781020055317548833439765
  | .p1897 => 2041694201525630781020055317548833439766
  | .p1901 => 2041694201525630781020055317548833439767
  | .p1911 => 2041694201525630781020055317548833439768
  | .p1923 j => 2041694201525630781020055317548833439769 + j * 1
  | .p1932 => 2041694201525630781038502061622542991385
  | .p1946 => 2041694201525630781038502061622542991386
  | .p1957 => 2041694201525630781038502061622542991387
  | .p2044 => 2041694201525630781038502061622542991388
  | .p2052 => 2041694201525630781038502061622542991389
  | .p2058 j => 2041694201525630781038502061622542991390 + j * 1
  | .p2086 => 2041694201525630781056948805696252543006
  | .p2089 j => 2041694201525630781056948805696252543007 + j * 1
  | .p2104 => 2041694201525630781075395549769962094623
  | .p2106 => 2041694201525630781075395549769962094624
  | .p2114 => 2041694201525630781075395549769962094625
  | .p2122 j => 2041694201525630781075395549769962094626 + j * 2
  | .p2125 j => 2041694201525630781075395549769962094627 + j * 2
  | .p2138 => 2041694201525630781112289037917381197858
  | .p2148 => 2041694201525630781112289037917381197859
  | .p2166 j => 2041694201525630781112289037917381197860 + j * 2
  | .p2192 j => 2041694201525630781112289037917381197861 + j * 2
  | .p2218 => 2041694201525630781149182526064800301092
  | .p2224 => 2041694201525630781149182526064800301093
  | .p2228 => 2041694201525630781149182526064800301094
  | .p2234 => 2041694201525630781149182526064800301095
  | .p2241 s => 2041694201525630781149182526064800301096 + s * 36893488147419103233
  | .p2262 s b => 2041694201525630781149182526064800301097 + s * 36893488147419103233 + b * 2
  | .p2283 s b => 2041694201525630781149182526064800301098 + s * 36893488147419103233 + b * 2
  | .p2311 => 2722258935367507708094378485002046275624
  | .p2315 => 2722258935367507708094378485002046275625
  | .p2321 => 2722258935367507708094378485002046275626
  | .p2332 l => 2722258935367507708094378485002046275627 + l * 2041694201525630781020055317548833439751
  | .p2373 l => 2722258935367507708094378485002046275628 + l * 2041694201525630781020055317548833439751
  | .p2377 l => 2722258935367507708094378485002046275629 + l * 2041694201525630781020055317548833439751
  | .p2417 l o => 2722258935367507708094378485002046275630 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2429 l o => 2722258935367507708094378485002046275631 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2443 l o => 2722258935367507708094378485002046275632 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2451 l o c => 2722258935367507708094378485002046275633 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706 + c * 1
  | .p2486 l o => 2722258935367507708112825229075755827249 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2493 l o => 2722258935367507708112825229075755827250 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2513 l o => 2722258935367507708112825229075755827251 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2517 l o c => 2722258935367507708112825229075755827252 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706 + c * 1
  | .p2527 l o => 2722258935367507708131271973149465378868 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2529 l o => 2722258935367507708131271973149465378869 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2536 l o => 2722258935367507708131271973149465378870 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2547 l o q => 2722258935367507708131271973149465378871 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706 + q * 4
  | .p2559 l o q => 2722258935367507708131271973149465378872 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706 + q * 4
  | .p2562 l o q => 2722258935367507708131271973149465378873 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706 + q * 4
  | .p2610 l o q => 2722258935367507708131271973149465378874 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706 + q * 4
  | .p2627 l o => 2722258935367507708205058949444303585335 + l * 2041694201525630781020055317548833439751 + o *
    110680464442257309706
  | .p2648 l => 4763953136893138489059093570329751060526 + l * 2041694201525630781020055317548833439751
  | .p2657 l c => 4763953136893138489059093570329751060527 + l * 2041694201525630781020055317548833439751 + c * 3
  | .p2662 l c => 4763953136893138489059093570329751060528 + l * 2041694201525630781020055317548833439751 + c * 3
  | .p2665 l c => 4763953136893138489059093570329751060529 + l * 2041694201525630781020055317548833439751 + c * 3
  | .p2691 l => 4763953136893138489114433802550879715375 + l * 2041694201525630781020055317548833439751
  | .p2696 l => 4763953136893138489114433802550879715376 + l * 2041694201525630781020055317548833439751
  | .p2700 l => 4763953136893138489114433802550879715377 + l * 2041694201525630781020055317548833439751
  | .p2714 j => 37662610412320084590160666244585706229861508256915206963243 + j * 2
  | .p2719 j => 37662610412320084590160666244585706229861508256915206963244 + j * 2
  | .p1969 j => 37662610412320084590160666244585706229898401745062626066475 + j * 2
  | .p1974 j => 37662610412320084590160666244585706229898401745062626066476 + j * 2
  | .p1980 => 37662610412320084590160666244585706229935295233210045169707
  | .p1984 => 37662610412320084590160666244585706229935295233210045169708
  | .p1988 => 37662610412320084590160666244585706229935295233210045169709
  | .p1993 => 37662610412320084590160666244585706229935295233210045169710
  | .p1997 => 37662610412320084590160666244585706229935295233210045169711
  | .p2002 => 37662610412320084590160666244585706229935295233210045169712
  | .p2006 => 37662610412320084590160666244585706229935295233210045169713
  | .p2011 => 37662610412320084590160666244585706229935295233210045169714
  | .p2018 => 37662610412320084590160666244585706229935295233210045169715
  | .p2021 => 37662610412320084590160666244585706229935295233210045169716
  | .p2028 => 37662610412320084590160666244585706229935295233210045169717
  | .p1790 => 37662610412320084590160666244585706229935295233210045169718
  | .p1798 => 37662610412320084590160666244585706229935295233210045169719
  | .p1799 => 37662610412320084590160666244585706229935295233210045169720
  | .p1804 => 37662610412320084590160666244585706229935295233210045169721
  | .p1809 => 37662610412320084590160666244585706229935295233210045169722
  | .p1615 => 37662610412320084590160666244585706229935295233210045169723
  | .p1617 => 37662610412320084590160666244585706229935295233210045169724
  | .p1620 => 37662610412320084590160666244585706229935295233210045169725

section
variable [AllocModel] [XHostV]

/-- The cut `p`. -/
def XAt (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : Pt → MachineState → Prop
  | .p87 => X87 k m i d0
  | .p97 j => X97 k m i d0 j
  | .p102 j => X102 k m i d0 j
  | .p1193 => X1193 k m i d0
  | .p1218 c => X1218 k m i d0 c
  | .p1267 => X1267 k m i d0
  | .p1296 c => X1296 k m i d0 c
  | .p1323 => X1323 k m i d0
  | .p1553 => X1553 k m i d0
  | .p1560 => X1560 k m i d0
  | .p1563 => X1563 k m i d0
  | .p1572 c => X1572 k m i d0 c
  | .p1612 => X1612 k m i d0
  | .p1649 => X1649 k m i d0
  | .p1652 => X1652 k m i d0
  | .p1661 t => X1661 k m i d0 t
  | .p1667 t => X1667 k m i d0 t
  | .p1678 t => X1678 k m i d0 t
  | .p1684 t => X1684 k m i d0 t
  | .p1694 t s => X1694 k m i d0 t s
  | .p1697 t s => X1697 k m i d0 t s
  | .p1703 t s => X1703 k m i d0 t s
  | .p1705 t s => X1705 k m i d0 t s
  | .p1717 t s => X1717 k m i d0 t s
  | .p1719 t s => X1719 k m i d0 t s
  | .p1727 t => X1727 k m i d0 t
  | .p1731 t => X1731 k m i d0 t
  | .p1743 => X1743 k m i d0
  | .p1754 => X1754 k m i d0
  | .p1759 => X1759 k m i d0
  | .p1773 => X1773 k m i d0
  | .p1788 => X1788 k m i d0
  | .p1820 w => X1820 k m i d0 w
  | .p1825 w => X1825 k m i d0 w
  | .p1833 => X1833 k m i d0
  | .p1840 => X1840 k m i d0
  | .p1846 => X1846 k m i d0
  | .p1852 => X1852 k m i d0
  | .p1854 => X1854 k m i d0
  | .p1858 => X1858 k m i d0
  | .p1869 => X1869 k m i d0
  | .p1897 => X1897 k m i d0
  | .p1901 => X1901 k m i d0
  | .p1911 => X1911 k m i d0
  | .p1923 j => X1923 k m i d0 j
  | .p1932 => X1932 k m i d0
  | .p1946 => X1946 k m i d0
  | .p1957 => X1957 k m i d0
  | .p2044 => X2044 k m i d0
  | .p2052 => X2052 k m i d0
  | .p2058 j => X2058 k m i d0 j
  | .p2086 => X2086 k m i d0
  | .p2089 j => X2089 k m i d0 j
  | .p2104 => X2104 k m i d0
  | .p2106 => X2106 k m i d0
  | .p2114 => X2114 k m i d0
  | .p2122 j => X2122 k m i d0 j
  | .p2125 j => X2125 k m i d0 j
  | .p2138 => X2138 k m i d0
  | .p2148 => X2148 k m i d0
  | .p2166 j => X2166 k m i d0 j
  | .p2192 j => X2192 k m i d0 j
  | .p2218 => X2218 k m i d0
  | .p2224 => X2224 k m i d0
  | .p2228 => X2228 k m i d0
  | .p2234 => X2234 k m i d0
  | .p2241 s => X2241 k m i d0 s
  | .p2262 s b => X2262 k m i d0 s b
  | .p2283 s b => X2283 k m i d0 s b
  | .p2311 => X2311 k m i d0
  | .p2315 => X2315 k m i d0
  | .p2321 => X2321 k m i d0
  | .p2332 l => X2332 k m i d0 l
  | .p2373 l => X2373 k m i d0 l
  | .p2377 l => X2377 k m i d0 l
  | .p2417 l o => X2417 k m i d0 l o
  | .p2429 l o => X2429 k m i d0 l o
  | .p2443 l o => X2443 k m i d0 l o
  | .p2451 l o c => X2451 k m i d0 l o c
  | .p2486 l o => X2486 k m i d0 l o
  | .p2493 l o => X2493 k m i d0 l o
  | .p2513 l o => X2513 k m i d0 l o
  | .p2517 l o c => X2517 k m i d0 l o c
  | .p2527 l o => X2527 k m i d0 l o
  | .p2529 l o => X2529 k m i d0 l o
  | .p2536 l o => X2536 k m i d0 l o
  | .p2547 l o q => X2547 k m i d0 l o q
  | .p2559 l o q => X2559 k m i d0 l o q
  | .p2562 l o q => X2562 k m i d0 l o q
  | .p2610 l o q => X2610 k m i d0 l o q
  | .p2627 l o => X2627 k m i d0 l o
  | .p2648 l => X2648 k m i d0 l
  | .p2657 l c => X2657 k m i d0 l c
  | .p2662 l c => X2662 k m i d0 l c
  | .p2665 l c => X2665 k m i d0 l c
  | .p2691 l => X2691 k m i d0 l
  | .p2696 l => X2696 k m i d0 l
  | .p2700 l => X2700 k m i d0 l
  | .p2714 j => X2714 k m i d0 j
  | .p2719 j => X2719 k m i d0 j
  | .p1969 j => X1969 k m i d0 j
  | .p1974 j => X1974 k m i d0 j
  | .p1980 => X1980 k m i d0
  | .p1984 => X1984 k m i d0
  | .p1988 => X1988 k m i d0
  | .p1993 => X1993 k m i d0
  | .p1997 => X1997 k m i d0
  | .p2002 => X2002 k m i d0
  | .p2006 => X2006 k m i d0
  | .p2011 => X2011 k m i d0
  | .p2018 => X2018 k m i d0
  | .p2021 => X2021 k m i d0
  | .p2028 => X2028 k m i d0
  | .p1790 => X1790 k m i d0
  | .p1798 => X1798 k m i d0
  | .p1799 => X1799 k m i d0
  | .p1804 => X1804 k m i d0
  | .p1809 => X1809 k m i d0
  | .p1615 => X1615 k m i d0
  | .p1617 => X1617 k m i d0
  | .p1620 => X1620 k m i d0

/-- The store with a child slot's meaning. -/
abbrev JC (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : MachineState → Prop := AtJ k m RVc BLc i d0

/-- To `Sponge::new`'s return (42 to 87). -/
def S42 (k : Nat) : Prop :=
  ∀ m, Pre m → PC m → ∀ i st, i < nC m → AtH k m i st → Eventually (stepX) (X87 k m i st.data.dmem) st

/-- What the head's memory `d0` keeps of the entry's, task `i` in range. -/
def M0 (m : MachineData) (i : Nat) (d0 : DataMem) : Prop := i < eOf m ∧ SameOutside m.dmem d0 (XT m i)

/-- A step from the cut family `A` to the cuts `B`. -/
def Stp {ι : Type} (A : MachineData → Nat → DataMem → ι → MachineState → Prop)
    (B : MachineData → Nat → DataMem → ι → MachineState → Prop) : Prop :=
  ∀ m, Pre m → PC m → ∀ i d0 j st, M0 m i d0 → A m i d0 j st → Eventually (stepX) (B m i d0 j) st

/-- From 87. -/
def S87 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X87 k m i d0) fun m i d0 _ st => X97 k m i d0 0 st
/-- From 97. -/
def S97 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X97 k m i d0 j) fun m i d0 j st => X102 k m i d0 j st
/-- From 102. -/
def S102 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X102 k m i d0 j) fun m i d0 j st => JC k m i d0 st ∨ X97 k m
    i d0 (j + 1) st ∨ X1193 k m i d0 st
/-- From 1193. -/
def S1193 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1193 k m i d0) fun m i d0 _ st => X1620 k m i d0 st ∨
    X1218 k m i d0 0 st
/-- From 1218. -/
def S1218 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1218 k m i d0 j) fun m i d0 j st => X1617 k m i d0 st ∨
    X1620 k m i d0 st ∨ X1267 k m i d0 st ∨ X1218 k m i d0 (j + 1) st
/-- From 1267. -/
def S1267 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1267 k m i d0) fun m i d0 _ st => X1296 k m i d0 0 st
/-- From 1296. -/
def S1296 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1296 k m i d0 j) fun m i d0 j st => X1296 k m i d0 (j + 1)
    st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st
/-- From 1323. -/
def S1323 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1323 k m i d0) fun m i d0 _ st => X1553 k m i d0 st ∨
    X1615 k m i d0 st
/-- From 1553. -/
def S1553 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1553 k m i d0) fun m i d0 _ st => X1615 k m i d0 st ∨
    X1560 k m i d0 st
/-- From 1560. -/
def S1560 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1560 k m i d0) fun m i d0 _ st => X1563 k m i d0 st
/-- From 1563. -/
def S1563 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1563 k m i d0) fun m i d0 _ st => X1615 k m i d0 st ∨
    X1572 k m i d0 0 st
/-- From 1572. -/
def S1572 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1572 k m i d0 j) fun m i d0 j st => X1572 k m i d0 (j + 1)
    st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st
/-- From 1612. -/
def S1612 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1612 k m i d0) fun m i d0 _ st => X1649 k m i d0 st ∨
    X1615 k m i d0 st
/-- From 1649. -/
def S1649 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1649 k m i d0) fun m i d0 _ st => X1652 k m i d0 st
/-- From 1652. -/
def S1652 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1652 k m i d0) fun m i d0 _ st => X1615 k m i d0 st ∨
    X1743 k m i d0 st ∨ X1661 k m i d0 0 st
/-- From 1661. -/
def S1661 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1661 k m i d0 j) fun m i d0 j st => X1667 k m i d0 j st
/-- From 1667. -/
def S1667 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1667 k m i d0 j) fun m i d0 j st => X1678 k m i d0 j st
/-- From 1678. -/
def S1678 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1678 k m i d0 j) fun m i d0 j st => X1799 k m i d0 st ∨
    X1684 k m i d0 j st
/-- From 1684. -/
def S1684 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1684 k m i d0 j) fun m i d0 j st => X1799 k m i d0 st ∨
    X1694 k m i d0 j 0 st
/-- From 1694. -/
def S1694 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X1694 k m i d0 j.1 j.2) fun m i d0 j st => X1697 k m
    i d0 j.1 j.2 st
/-- From 1697. -/
def S1697 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X1697 k m i d0 j.1 j.2) fun m i d0 j st => X1703 k m
    i d0 j.1 j.2 st ∨ X1705 k m i d0 j.1 j.2 st
/-- From 1703. -/
def S1703 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X1703 k m i d0 j.1 j.2) fun m i d0 j st => X1705 k m
    i d0 j.1 j.2 st
/-- From 1705. -/
def S1705 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X1705 k m i d0 j.1 j.2) fun m i d0 j st => X1717 k m
    i d0 j.1 j.2 st ∨ X1719 k m i d0 j.1 j.2 st
/-- From 1717. -/
def S1717 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X1717 k m i d0 j.1 j.2) fun m i d0 j st => X1719 k m
    i d0 j.1 j.2 st
/-- From 1719. -/
def S1719 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X1719 k m i d0 j.1 j.2) fun m i d0 j st => X1694 k m
    i d0 j.1 (j.2 + 1) st ∨ X1727 k m i d0 j.1 st
/-- From 1727. -/
def S1727 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1727 k m i d0 j) fun m i d0 j st => X1731 k m i d0 j st
/-- From 1731. -/
def S1731 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1731 k m i d0 j) fun m i d0 j st => X1661 k m i d0 (j + 1)
    st ∨ X1743 k m i d0 st
/-- From 1743. -/
def S1743 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1743 k m i d0) fun m i d0 _ st => X1804 k m i d0 st ∨
    X1754 k m i d0 st
/-- From 1754. -/
def S1754 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1754 k m i d0) fun m i d0 _ st => X1804 k m i d0 st ∨
    X1759 k m i d0 st
/-- From 1759. -/
def S1759 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1759 k m i d0) fun m i d0 _ st => X1804 k m i d0 st ∨
    X1773 k m i d0 st
/-- From 1773. -/
def S1773 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1773 k m i d0) fun m i d0 _ st => X1788 k m i d0 st
/-- From 1788. -/
def S1788 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1788 k m i d0) fun m i d0 _ st => X1820 k m i d0 2 st ∨
    X1790 k m i d0 st
/-- From 1820. -/
def S1820 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1820 k m i d0 j) fun m i d0 j st => X1825 k m i d0 j st
/-- From 1825. -/
def S1825 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1825 k m i d0 j) fun m i d0 j st => X1790 k m i d0 st ∨
    X1820 k m i d0 (j + 1) st ∨ X1833 k m i d0 st
/-- From 1833. -/
def S1833 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1833 k m i d0) fun m i d0 _ st => X1840 k m i d0 st
/-- From 1840. -/
def S1840 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1840 k m i d0) fun m i d0 _ st => X1790 k m i d0 st ∨
    X1846 k m i d0 st
/-- From 1846. -/
def S1846 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1846 k m i d0) fun m i d0 _ st => X1790 k m i d0 st ∨
    X1852 k m i d0 st
/-- From 1852. -/
def S1852 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1852 k m i d0) fun m i d0 _ st => X1854 k m i d0 st
/-- From 1854. -/
def S1854 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1854 k m i d0) fun m i d0 _ st => X1858 k m i d0 st
/-- From 1858. -/
def S1858 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1858 k m i d0) fun m i d0 _ st => X1790 k m i d0 st ∨
    X1869 k m i d0 st
/-- From 1869. -/
def S1869 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1869 k m i d0) fun m i d0 _ st => X1901 k m i d0 st ∨
    X1897 k m i d0 st
/-- From 1897. -/
def S1897 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1897 k m i d0) fun m i d0 _ st => X1911 k m i d0 st
/-- From 1901. -/
def S1901 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1901 k m i d0) fun m i d0 _ st => X1911 k m i d0 st
/-- From 1911. -/
def S1911 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1911 k m i d0) fun m i d0 _ st => X1932 k m i d0 st ∨
    X1923 k m i d0 0 st
/-- From 1923. -/
def S1923 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1923 k m i d0 j) fun m i d0 j st => X1923 k m i d0 (j + 1)
    st ∨ X1932 k m i d0 st
/-- From 1932. -/
def S1932 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1932 k m i d0) fun m i d0 _ st => X1946 k m i d0 st
/-- From 1946. -/
def S1946 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1946 k m i d0) fun m i d0 _ st => X1957 k m i d0 st
/-- From 1957. -/
def S1957 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1957 k m i d0) fun m i d0 _ st => X1969 k m i d0 0 st ∨
    X2044 k m i d0 st
/-- From 2044. -/
def S2044 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2044 k m i d0) fun m i d0 _ st => X2052 k m i d0 st
/-- From 2052. -/
def S2052 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2052 k m i d0) fun m i d0 _ st => X2058 k m i d0 0 st
/-- From 2058. -/
def S2058 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2058 k m i d0 j) fun m i d0 j st => X2058 k m i d0 (j + 1)
    st ∨ X2086 k m i d0 st
/-- From 2086. -/
def S2086 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2086 k m i d0) fun m i d0 _ st => X2089 k m i d0 0 st
/-- From 2089. -/
def S2089 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2089 k m i d0 j) fun m i d0 j st => X2089 k m i d0 (j + 1)
    st ∨ X2104 k m i d0 st
/-- From 2104. -/
def S2104 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2104 k m i d0) fun m i d0 _ st => X2106 k m i d0 st
/-- From 2106. -/
def S2106 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2106 k m i d0) fun m i d0 _ st => X2114 k m i d0 st
/-- From 2114. -/
def S2114 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2114 k m i d0) fun m i d0 _ st => X2122 k m i d0 0 st
/-- From 2122. -/
def S2122 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2122 k m i d0 j) fun m i d0 j st => X2125 k m i d0 j st
/-- From 2125. -/
def S2125 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2125 k m i d0 j) fun m i d0 j st => X2122 k m i d0 (j + 1)
    st ∨ X2138 k m i d0 st
/-- From 2138. -/
def S2138 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2138 k m i d0) fun m i d0 _ st => X2148 k m i d0 st
/-- From 2148. -/
def S2148 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2148 k m i d0) fun m i d0 _ st => X2224 k m i d0 st ∨
    X2218 k m i d0 st ∨ X2166 k m i d0 0 st
/-- From 2166. -/
def S2166 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2166 k m i d0 j) fun m i d0 j st => X2224 k m i d0 st ∨
    X2218 k m i d0 st ∨ X2166 k m i d0 (j + 1) st ∨ X2192 k m i d0 j st
/-- From 2192. -/
def S2192 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2192 k m i d0 j) fun m i d0 j st => X2166 k m i d0 (j + 1)
    st ∨ X2224 k m i d0 st ∨ X2218 k m i d0 st
/-- From 2218. -/
def S2218 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2218 k m i d0) fun m i d0 _ st => X2224 k m i d0 st
/-- From 2224. -/
def S2224 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2224 k m i d0) fun m i d0 _ st => X2234 k m i d0 st ∨
    X2228 k m i d0 st
/-- From 2228. -/
def S2228 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2228 k m i d0) fun m i d0 _ st => X2234 k m i d0 st
/-- From 2234. -/
def S2234 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2234 k m i d0) fun m i d0 _ st => X2241 k m i d0 0 st
/-- From 2241. -/
def S2241 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2241 k m i d0 j) fun m i d0 j st => X2241 k m i d0 (j + 1)
    st ∨ X2311 k m i d0 st ∨ X2262 k m i d0 j 0 st
/-- From 2262. -/
def S2262 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2262 k m i d0 j.1 j.2) fun m i d0 j st => X2262 k m
    i d0 j.1 (j.2 + 1) st ∨ X2241 k m i d0 (j.1 + 1) st ∨ X2311 k m i d0 st ∨ X2283 k m i d0 j.1 j.2 st
/-- From 2283. -/
def S2283 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2283 k m i d0 j.1 j.2) fun m i d0 j st => X2262 k m
    i d0 j.1 (j.2 + 1) st ∨ X2241 k m i d0 (j.1 + 1) st ∨ X2311 k m i d0 st
/-- From 2311. -/
def S2311 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2311 k m i d0) fun m i d0 _ st => X2321 k m i d0 st ∨
    X2315 k m i d0 st
/-- From 2315. -/
def S2315 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2315 k m i d0) fun m i d0 _ st => X2321 k m i d0 st
/-- From 2321. -/
def S2321 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2321 k m i d0) fun m i d0 _ st => X2714 k m i d0 0 st ∨
    X2332 k m i d0 0 st
/-- From 2332. -/
def S2332 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2332 k m i d0 j) fun m i d0 j st => X2373 k m i d0 j st
/-- From 2373. -/
def S2373 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2373 k m i d0 j) fun m i d0 j st => X2377 k m i d0 j st
/-- From 2377. -/
def S2377 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2377 k m i d0 j) fun m i d0 j st => X2691 k m i d0 j st ∨
    X2648 k m i d0 j st ∨ X2417 k m i d0 j 0 st
/-- From 2417. -/
def S2417 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2417 k m i d0 j.1 j.2) fun m i d0 j st => X2443 k m
    i d0 j.1 j.2 st ∨ X2429 k m i d0 j.1 j.2 st
/-- From 2429. -/
def S2429 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2429 k m i d0 j.1 j.2) fun m i d0 j st => X2443 k m
    i d0 j.1 j.2 st
/-- From 2443. -/
def S2443 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2443 k m i d0 j.1 j.2) fun m i d0 j st => X2486 k m
    i d0 j.1 j.2 st ∨ X2451 k m i d0 j.1 j.2 0 st
/-- From 2451. -/
def S2451 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat × Nat) => X2451 k m i d0 j.1 j.2.1 j.2.2) fun m i d0 j st
    => X2451 k m i d0 j.1 j.2.1 (j.2.2 + 1) st ∨ X2486 k m i d0 j.1 j.2.1 st
/-- From 2486. -/
def S2486 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2486 k m i d0 j.1 j.2) fun m i d0 j st => X2536 k m
    i d0 j.1 j.2 st ∨ X2513 k m i d0 j.1 j.2 st ∨ X2493 k m i d0 j.1 j.2 st
/-- From 2493. -/
def S2493 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2493 k m i d0 j.1 j.2) fun m i d0 j st => X2536 k m
    i d0 j.1 j.2 st ∨ X2513 k m i d0 j.1 j.2 st
/-- From 2513. -/
def S2513 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2513 k m i d0 j.1 j.2) fun m i d0 j st => X2517 k m
    i d0 j.1 j.2 0 st
/-- From 2517. -/
def S2517 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat × Nat) => X2517 k m i d0 j.1 j.2.1 j.2.2) fun m i d0 j st
    => X2517 k m i d0 j.1 j.2.1 (j.2.2 + 1) st ∨ X2527 k m i d0 j.1 j.2.1 st
/-- From 2527. -/
def S2527 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2527 k m i d0 j.1 j.2) fun m i d0 j st => X2529 k m
    i d0 j.1 j.2 st
/-- From 2529. -/
def S2529 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2529 k m i d0 j.1 j.2) fun m i d0 j st => X2627 k m
    i d0 j.1 j.2 st ∨ X2547 k m i d0 j.1 j.2 0 st
/-- From 2536. -/
def S2536 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2536 k m i d0 j.1 j.2) fun m i d0 j st => X2627 k m
    i d0 j.1 j.2 st ∨ X2547 k m i d0 j.1 j.2 0 st
/-- From 2547. -/
def S2547 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat × Nat) => X2547 k m i d0 j.1 j.2.1 j.2.2) fun m i d0 j st
    => X2610 k m i d0 j.1 j.2.1 j.2.2 st ∨ X2559 k m i d0 j.1 j.2.1 j.2.2 st
/-- From 2559. -/
def S2559 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat × Nat) => X2559 k m i d0 j.1 j.2.1 j.2.2) fun m i d0 j st
    => X2562 k m i d0 j.1 j.2.1 j.2.2 st
/-- From 2562. -/
def S2562 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat × Nat) => X2562 k m i d0 j.1 j.2.1 j.2.2) fun m i d0 j st
    => X2610 k m i d0 j.1 j.2.1 j.2.2 st
/-- From 2610. -/
def S2610 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat × Nat) => X2610 k m i d0 j.1 j.2.1 j.2.2) fun m i d0 j st
    => X2547 k m i d0 j.1 j.2.1 (j.2.2 + 1) st ∨ X2627 k m i d0 j.1 j.2.1 st
/-- From 2627. -/
def S2627 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2627 k m i d0 j.1 j.2) fun m i d0 j st => X2417 k m
    i d0 j.1 (j.2 + 1) st ∨ X2648 k m i d0 j.1 st
/-- From 2648. -/
def S2648 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2648 k m i d0 j) fun m i d0 j st => X2691 k m i d0 j st ∨
    X2657 k m i d0 j 0 st
/-- From 2657. -/
def S2657 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2657 k m i d0 j.1 j.2) fun m i d0 j st => X2662 k m
    i d0 j.1 j.2 st
/-- From 2662. -/
def S2662 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2662 k m i d0 j.1 j.2) fun m i d0 j st => X2665 k m
    i d0 j.1 j.2 st
/-- From 2665. -/
def S2665 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat × Nat) => X2665 k m i d0 j.1 j.2) fun m i d0 j st => X2657 k m
    i d0 j.1 (j.2 + 1) st ∨ X2691 k m i d0 j.1 st
/-- From 2691. -/
def S2691 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2691 k m i d0 j) fun m i d0 j st => X2696 k m i d0 j st
/-- From 2696. -/
def S2696 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2696 k m i d0 j) fun m i d0 j st => X2332 k m i d0 (j + 1)
    st ∨ X2714 k m i d0 0 st ∨ X2700 k m i d0 j st
/-- From 2700. -/
def S2700 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2700 k m i d0 j) fun m i d0 j st => X2332 k m i d0 (j + 1)
    st ∨ X2714 k m i d0 0 st
/-- From 2714. -/
def S2714 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2714 k m i d0 j) fun m i d0 j st => X2714 k m i d0 (j + 1)
    st ∨ X1980 k m i d0 st ∨ X2719 k m i d0 j st
/-- From 2719. -/
def S2719 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X2719 k m i d0 j) fun m i d0 j st => X2714 k m i d0 (j + 1)
    st ∨ X1980 k m i d0 st
/-- From 1969. -/
def S1969 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1969 k m i d0 j) fun m i d0 j st => X1974 k m i d0 j st
/-- From 1974. -/
def S1974 (k : Nat) : Prop := Stp (fun m i d0 (j : Nat) => X1974 k m i d0 j) fun m i d0 j st => X1969 k m i d0 (j + 1)
    st ∨ X1980 k m i d0 st
/-- From 1980. -/
def S1980 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1980 k m i d0) fun m i d0 _ st => X1984 k m i d0 st
/-- From 1984. -/
def S1984 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1984 k m i d0) fun m i d0 _ st => X1993 k m i d0 st ∨
    X1988 k m i d0 st
/-- From 1988. -/
def S1988 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1988 k m i d0) fun m i d0 _ st => X1993 k m i d0 st
/-- From 1993. -/
def S1993 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1993 k m i d0) fun m i d0 _ st => X2002 k m i d0 st ∨
    X1997 k m i d0 st
/-- From 1997. -/
def S1997 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1997 k m i d0) fun m i d0 _ st => X2002 k m i d0 st
/-- From 2002. -/
def S2002 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2002 k m i d0) fun m i d0 _ st => X2028 k m i d0 st ∨
    X2021 k m i d0 st ∨ X2018 k m i d0 st ∨ X2011 k m i d0 st ∨ X2006 k m i d0 st
/-- From 2006. -/
def S2006 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2006 k m i d0) fun m i d0 _ st => X2028 k m i d0 st ∨
    X2021 k m i d0 st ∨ X2018 k m i d0 st ∨ X2011 k m i d0 st
/-- From 2011. -/
def S2011 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2011 k m i d0) fun m i d0 _ st => X2028 k m i d0 st ∨
    X2021 k m i d0 st ∨ X2018 k m i d0 st
/-- From 2018. -/
def S2018 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2018 k m i d0) fun m i d0 _ st => X2021 k m i d0 st
/-- From 2021. -/
def S2021 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2021 k m i d0) fun m i d0 _ st => JC k m i d0 st
/-- From 2028. -/
def S2028 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X2028 k m i d0) fun m i d0 _ st => JC k m i d0 st
/-- From 1790. -/
def S1790 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1790 k m i d0) fun m i d0 _ st => X1615 k m i d0 st ∨
    X1798 k m i d0 st
/-- From 1798. -/
def S1798 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1798 k m i d0) fun m i d0 _ st => X1615 k m i d0 st
/-- From 1799. -/
def S1799 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1799 k m i d0) fun m i d0 _ st => X1804 k m i d0 st
/-- From 1804. -/
def S1804 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1804 k m i d0) fun m i d0 _ st => X1809 k m i d0 st
/-- From 1809. -/
def S1809 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1809 k m i d0) fun m i d0 _ st => X1615 k m i d0 st
/-- From 1615. -/
def S1615 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1615 k m i d0) fun m i d0 _ st => X1617 k m i d0 st
/-- From 1617. -/
def S1617 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1617 k m i d0) fun m i d0 _ st => X1620 k m i d0 st
/-- From 1620. -/
def S1620 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1620 k m i d0) fun m i d0 _ st => JC k m i d0 st

/-- **The steps**. -/
structure Steps (k : Nat) : Prop where
  s42 : S42 k
  s87 : S87 k
  s97 : S97 k
  s102 : S102 k
  s1193 : S1193 k
  s1218 : S1218 k
  s1267 : S1267 k
  s1296 : S1296 k
  s1323 : S1323 k
  s1553 : S1553 k
  s1560 : S1560 k
  s1563 : S1563 k
  s1572 : S1572 k
  s1612 : S1612 k
  s1649 : S1649 k
  s1652 : S1652 k
  s1661 : S1661 k
  s1667 : S1667 k
  s1678 : S1678 k
  s1684 : S1684 k
  s1694 : S1694 k
  s1697 : S1697 k
  s1703 : S1703 k
  s1705 : S1705 k
  s1717 : S1717 k
  s1719 : S1719 k
  s1727 : S1727 k
  s1731 : S1731 k
  s1743 : S1743 k
  s1754 : S1754 k
  s1759 : S1759 k
  s1773 : S1773 k
  s1788 : S1788 k
  s1820 : S1820 k
  s1825 : S1825 k
  s1833 : S1833 k
  s1840 : S1840 k
  s1846 : S1846 k
  s1852 : S1852 k
  s1854 : S1854 k
  s1858 : S1858 k
  s1869 : S1869 k
  s1897 : S1897 k
  s1901 : S1901 k
  s1911 : S1911 k
  s1923 : S1923 k
  s1932 : S1932 k
  s1946 : S1946 k
  s1957 : S1957 k
  s2044 : S2044 k
  s2052 : S2052 k
  s2058 : S2058 k
  s2086 : S2086 k
  s2089 : S2089 k
  s2104 : S2104 k
  s2106 : S2106 k
  s2114 : S2114 k
  s2122 : S2122 k
  s2125 : S2125 k
  s2138 : S2138 k
  s2148 : S2148 k
  s2166 : S2166 k
  s2192 : S2192 k
  s2218 : S2218 k
  s2224 : S2224 k
  s2228 : S2228 k
  s2234 : S2234 k
  s2241 : S2241 k
  s2262 : S2262 k
  s2283 : S2283 k
  s2311 : S2311 k
  s2315 : S2315 k
  s2321 : S2321 k
  s2332 : S2332 k
  s2373 : S2373 k
  s2377 : S2377 k
  s2417 : S2417 k
  s2429 : S2429 k
  s2443 : S2443 k
  s2451 : S2451 k
  s2486 : S2486 k
  s2493 : S2493 k
  s2513 : S2513 k
  s2517 : S2517 k
  s2527 : S2527 k
  s2529 : S2529 k
  s2536 : S2536 k
  s2547 : S2547 k
  s2559 : S2559 k
  s2562 : S2562 k
  s2610 : S2610 k
  s2627 : S2627 k
  s2648 : S2648 k
  s2657 : S2657 k
  s2662 : S2662 k
  s2665 : S2665 k
  s2691 : S2691 k
  s2696 : S2696 k
  s2700 : S2700 k
  s2714 : S2714 k
  s2719 : S2719 k
  s1969 : S1969 k
  s1974 : S1974 k
  s1980 : S1980 k
  s1984 : S1984 k
  s1988 : S1988 k
  s1993 : S1993 k
  s1997 : S1997 k
  s2002 : S2002 k
  s2006 : S2006 k
  s2011 : S2011 k
  s2018 : S2018 k
  s2021 : S2021 k
  s2028 : S2028 k
  s1790 : S1790 k
  s1798 : S1798 k
  s1799 : S1799 k
  s1804 : S1804 k
  s1809 : S1809 k
  s1615 : S1615 k
  s1617 : S1617 k
  s1620 : S1620 k

end

end

end X86.Pilot.NewCall0CComp
