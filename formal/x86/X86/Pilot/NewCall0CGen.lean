module

public import X86.Pilot.NewCall0CSteps

/-!
# `New_call`: a child slot's steps raise the rank

`gen`: from any cut, a step reaches a cut of higher rank (below `bnd`) or the store. Written by
`scratchpad/nc0c/gen.py`.
-/

namespace X86.Pilot.NewCall0CComp

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0CCuts

@[expose] public section

section
variable [AllocModel] [XHost]

/-- What a cut's step reaches: a cut of higher rank, or the store. -/
def Nx (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (p : Pt) (st : MachineState) : Prop :=
  (∃ p', rk p < rk p' ∧ rk p' < bnd ∧ XAt k m i d0 p' st) ∨ JC k m i d0 st

theorem nx {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {p : Pt} (p' : Pt) {st : MachineState}
    (h : XAt k m i d0 p' st) (hr : rk p < rk p') (hb : rk p' < bnd) : Nx k m i d0 p st :=
  .inl ⟨p', hr, hb, h⟩


/-- **Each step raises the rank**. -/
theorem gen {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem}
    (h0 : M0 m i d0) :
    ∀ (p : Pt) (st : MachineState), XAt k m i d0 p st → Eventually (stepX) (Nx k m i d0 p) st
  | .p87, st, h => Eventually.mono (hs.s87 m hpre hc i d0 () st h0 h) fun _ h' => by
      (have := h'.lt; exact nx (.p97 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p97 j, st, h => Eventually.mono (hs.s97 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p102 j) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p102 j, st, h => Eventually.mono (hs.s102 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · exact .inr h'
      · (have := h'.lt; exact nx (.p97 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1193 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1193, st, h => Eventually.mono (hs.s1193 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1620 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1218 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1218 c, st, h => Eventually.mono (hs.s1218 m hpre hc i d0 c st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1620 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1267 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1218 (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1267, st, h => Eventually.mono (hs.s1267 m hpre hc i d0 () st h0 h) fun _ h' => by
      (have := h'.lt; exact nx (.p1296 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1296 c, st, h => Eventually.mono (hs.s1296 m hpre hc i d0 c st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p1296 (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1615 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1323 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1323, st, h => Eventually.mono (hs.s1323 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1553 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1615 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1553, st, h => Eventually.mono (hs.s1553 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1615 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1560 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1560, st, h => Eventually.mono (hs.s1560 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1563 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1563, st, h => Eventually.mono (hs.s1563 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1615 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1572 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1572 c, st, h => Eventually.mono (hs.s1572 m hpre hc i d0 c st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p1572 (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1615 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1612 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1612, st, h => Eventually.mono (hs.s1612 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1649 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1649, st, h => Eventually.mono (hs.s1649 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1652 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1652, st, h => Eventually.mono (hs.s1652 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1743 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1661 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1661 t, st, h => Eventually.mono (hs.s1661 m hpre hc i d0 t st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p1667 t) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1667 t, st, h => Eventually.mono (hs.s1667 m hpre hc i d0 t st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p1678 t) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1678 t, st, h => Eventually.mono (hs.s1678 m hpre hc i d0 t st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1809 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1804 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1684 t) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1684 t, st, h => Eventually.mono (hs.s1684 m hpre hc i d0 t st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1809 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1804 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1694 t 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1694 t s, st, h => Eventually.mono (hs.s1694 m hpre hc i d0 (t, s) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p1697 t s) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1697 t s, st, h => Eventually.mono (hs.s1697 m hpre hc i d0 (t, s) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h' | h' | h'
      · (have := h'.lt; exact nx (.p1694 t (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p1661 (t + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1743 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1731 t) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p1717 t s) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p1703 t s) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1703 t s, st, h => Eventually.mono (hs.s1703 m hpre hc i d0 (t, s) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h' | h'
      · (have := h'.lt; exact nx (.p1694 t (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p1661 (t + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1743 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1731 t) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p1717 t s) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1717 t s, st, h => Eventually.mono (hs.s1717 m hpre hc i d0 (t, s) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · (have := h'.lt; exact nx (.p1694 t (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p1661 (t + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1743 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1731 t) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1731 t, st, h => Eventually.mono (hs.s1731 m hpre hc i d0 t st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p1661 (t + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1743 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1743, st, h => Eventually.mono (hs.s1743 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1809 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1754 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1754, st, h => Eventually.mono (hs.s1754 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1809 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1759 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1759, st, h => Eventually.mono (hs.s1759 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1809 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1773 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1773, st, h => Eventually.mono (hs.s1773 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1788 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1788, st, h => Eventually.mono (hs.s1788 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p1820 2) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1798 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1820 w, st, h => Eventually.mono (hs.s1820 m hpre hc i d0 w st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p1825 w) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1825 w, st, h => Eventually.mono (hs.s1825 m hpre hc i d0 w st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1798 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1820 (w + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1833 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1833, st, h => Eventually.mono (hs.s1833 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1840 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1840, st, h => Eventually.mono (hs.s1840 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1798 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1846 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1846, st, h => Eventually.mono (hs.s1846 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1798 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1852 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1852, st, h => Eventually.mono (hs.s1852 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1854 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1854, st, h => Eventually.mono (hs.s1854 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1858 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1858, st, h => Eventually.mono (hs.s1858 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1798 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1869 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1869, st, h => Eventually.mono (hs.s1869 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1911 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1897 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1897, st, h => Eventually.mono (hs.s1897 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1911 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1911, st, h => Eventually.mono (hs.s1911 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1946 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1923 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1923 j, st, h => Eventually.mono (hs.s1923 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p1923 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1946 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1946, st, h => Eventually.mono (hs.s1946 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1957 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1957, st, h => Eventually.mono (hs.s1957 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p1969 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2044 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2044, st, h => Eventually.mono (hs.s2044 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2052 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2052, st, h => Eventually.mono (hs.s2052 m hpre hc i d0 () st h0 h) fun _ h' => by
      (have := h'.lt; exact nx (.p2058 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2058 j, st, h => Eventually.mono (hs.s2058 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2058 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2086 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2086, st, h => Eventually.mono (hs.s2086 m hpre hc i d0 () st h0 h) fun _ h' => by
      (have := h'.lt; exact nx (.p2089 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2089 j, st, h => Eventually.mono (hs.s2089 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2089 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2104 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2104, st, h => Eventually.mono (hs.s2104 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2106 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2106, st, h => Eventually.mono (hs.s2106 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2114 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2114, st, h => Eventually.mono (hs.s2114 m hpre hc i d0 () st h0 h) fun _ h' => by
      (have := h'.lt; exact nx (.p2122 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2122 j, st, h => Eventually.mono (hs.s2122 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2125 j) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2125 j, st, h => Eventually.mono (hs.s2125 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2122 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2138 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2138, st, h => Eventually.mono (hs.s2138 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2148 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2148, st, h => Eventually.mono (hs.s2148 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p2224 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2218 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p2166 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2166 j, st, h => Eventually.mono (hs.s2166 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · exact nx .p2224 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2218 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p2166 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2192 j) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2192 j, st, h => Eventually.mono (hs.s2192 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2166 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2224 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2218 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2218, st, h => Eventually.mono (hs.s2218 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2224 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2224, st, h => Eventually.mono (hs.s2224 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p2234 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2228 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2228, st, h => Eventually.mono (hs.s2228 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2234 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2234, st, h => Eventually.mono (hs.s2234 m hpre hc i d0 () st h0 h) fun _ h' => by
      (have := h'.lt; exact nx (.p2241 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2241 s, st, h => Eventually.mono (hs.s2241 m hpre hc i d0 s st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2241 (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2311 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p2262 s 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2262 s b, st, h => Eventually.mono (hs.s2262 m hpre hc i d0 (s, b) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h' | h'
      · (have := h'.lt; exact nx (.p2262 s (b + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2241 (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2311 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p2283 s b) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2283 s b, st, h => Eventually.mono (hs.s2283 m hpre hc i d0 (s, b) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2262 s (b + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2241 (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p2311 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2311, st, h => Eventually.mono (hs.s2311 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p2321 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2315 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2315, st, h => Eventually.mono (hs.s2315 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2321 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2321, st, h => Eventually.mono (hs.s2321 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2714 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2332 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2332 l, st, h => Eventually.mono (hs.s2332 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2373 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2373 l, st, h => Eventually.mono (hs.s2373 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2377 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2377 l, st, h => Eventually.mono (hs.s2377 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2691 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2648 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2417 l 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2417 l o, st, h => Eventually.mono (hs.s2417 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2443 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2429 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2429 l o, st, h => Eventually.mono (hs.s2429 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2443 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2443 l o, st, h => Eventually.mono (hs.s2443 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2486 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2451 l o 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2451 l o c, st, h => Eventually.mono (hs.s2451 m hpre hc i d0 (l, o, c) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2451 l o (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2486 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2486 l o, st, h => Eventually.mono (hs.s2486 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2536 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2513 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2493 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2493 l o, st, h => Eventually.mono (hs.s2493 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2536 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2513 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2513 l o, st, h => Eventually.mono (hs.s2513 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2517 l o 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2517 l o c, st, h => Eventually.mono (hs.s2517 m hpre hc i d0 (l, o, c) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2517 l o (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2527 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2527 l o, st, h => Eventually.mono (hs.s2527 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2529 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2529 l o, st, h => Eventually.mono (hs.s2529 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2627 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2547 l o 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2536 l o, st, h => Eventually.mono (hs.s2536 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2627 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2547 l o 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2547 l o q, st, h => Eventually.mono (hs.s2547 m hpre hc i d0 (l, o, q) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2610 l o q) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2559 l o q) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2559 l o q, st, h => Eventually.mono (hs.s2559 m hpre hc i d0 (l, o, q) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2562 l o q) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2562 l o q, st, h => Eventually.mono (hs.s2562 m hpre hc i d0 (l, o, q) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2610 l o q) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2610 l o q, st, h => Eventually.mono (hs.s2610 m hpre hc i d0 (l, o, q) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2547 l o (q + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2627 l o) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2627 l o, st, h => Eventually.mono (hs.s2627 m hpre hc i d0 (l, o) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2417 l (o + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2648 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2648 l, st, h => Eventually.mono (hs.s2648 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2691 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2657 l 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2657 l c, st, h => Eventually.mono (hs.s2657 m hpre hc i d0 (l, c) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2662 l c) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2662 l c, st, h => Eventually.mono (hs.s2662 m hpre hc i d0 (l, c) st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2665 l c) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2665 l c, st, h => Eventually.mono (hs.s2665 m hpre hc i d0 (l, c) st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2657 l (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2691 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2691 l, st, h => Eventually.mono (hs.s2691 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      (have := h'.lt; exact nx (.p2696 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2696 l, st, h => Eventually.mono (hs.s2696 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2332 (l + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2714 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2700 l) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2700 l, st, h => Eventually.mono (hs.s2700 m hpre hc i d0 l st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2332 (l + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · (have := h'.lt; exact nx (.p2714 0) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2714 j, st, h => Eventually.mono (hs.s2714 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p2714 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1984 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p2719 j) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p2719 j, st, h => Eventually.mono (hs.s2719 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p2714 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1984 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1969 j, st, h => Eventually.mono (hs.s1969 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · (have := h'.lt; exact nx (.p1969 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1984 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · (have := h'.lt; exact nx (.p1974 j) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
  | .p1974 j, st, h => Eventually.mono (hs.s1974 m hpre hc i d0 j st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · (have := h'.lt; exact nx (.p1969 (j + 1)) h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega))
      · exact nx .p1984 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1984, st, h => Eventually.mono (hs.s1984 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1993 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1988 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1988, st, h => Eventually.mono (hs.s1988 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1993 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1993, st, h => Eventually.mono (hs.s1993 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p2002 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1997 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1997, st, h => Eventually.mono (hs.s1997 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2002 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2002, st, h => Eventually.mono (hs.s2002 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h' | h' | h'
      · exact nx .p2028 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2021 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2018 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2011 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2006 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2006, st, h => Eventually.mono (hs.s2006 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h' | h'
      · exact nx .p2028 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2021 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2018 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2011 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2011, st, h => Eventually.mono (hs.s2011 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h' | h'
      · exact nx .p2028 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2021 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p2018 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2018, st, h => Eventually.mono (hs.s2018 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p2021 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p2021, st, h => Eventually.mono (hs.s2021 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact .inr h'
  | .p2028, st, h => Eventually.mono (hs.s2028 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact .inr h'
  | .p1798, st, h => Eventually.mono (hs.s1798 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1804, st, h => Eventually.mono (hs.s1804 m hpre hc i d0 () st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
      · exact nx .p1809 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1809, st, h => Eventually.mono (hs.s1809 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1615, st, h => Eventually.mono (hs.s1615 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1617 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1617, st, h => Eventually.mono (hs.s1617 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact nx .p1620 h' (by simp only [rk]; omega) (by simp only [rk, bnd]; omega)
  | .p1620, st, h => Eventually.mono (hs.s1620 m hpre hc i d0 () st h0 h) fun _ h' => by
      exact .inr h'

end

end

end X86.Pilot.NewCall0CComp
