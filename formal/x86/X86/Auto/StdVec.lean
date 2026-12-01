module

public import X86.Auto.Outer
public import X86.Std.WithCap

/-!
# Vectors across cuts: the registry entry carried, `with_capacity`'s header, `free` with outer ranges

- `At2H.leafLive`: a leaf keeps the registry (`live`) when the registry is an outer range and the leaf writes inside
  its cut's regions (decided: `limOf S` within the regions' sizes). So a registry entry an allocator rule handed to
  the next cut (`P'` from `MallocPost`'s `Adds`: `live d p = some n`) is carried through every leaf by the invariant.
- `vecAt_new`: `Vec::with_capacity`'s header `(c, p, 0)` written by a leaf over a block `p` the registry has at
  `c e` bytes (the carried entry), data memory, apart from the registry and the header: the empty vector (`VecAt`).
- `At2H.freeJ`: `free` of the first heap range with outer ranges `allocO ++ J` (after allocating callees, or over an
  erased entry: a caller's vector's block `X`, made a heap range by `.heapAdd` (`outToHeap`) from `xJ`, is not data
  memory at the erased entry, so `free`'s `hborn` holds there; the contract's frame comes back by `erase_frame`).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {O J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

/-- **A leaf keeps the registry**: the registry an outer range, the leaf's writes inside its cut's regions. -/
theorem At2H.leafLive (hA : At2H k m0 fsz O A P g st) (hO : ((base, size) : BitVec 64 × Nat) ∈ O)
    (hlim : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') : live d'.dmem = live st.data.dmem := by
  refine live_congr fun i hi => hm.sameOutside_within hA.wf (writesWithin_limOf S) _ fun h => ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
  have hq' := of_decide_eq_true (List.all_eq_true.mp hlim q hq)
  rw [sizeAt_of hbA] at hq'
  have hap := hA.outer q.1 b sz hbA _ hO
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  unfold Apart at hap
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  dsimp only at hap
  omega

end

section
variable [AllocModel]

/-- **`Vec::with_capacity`'s header over a carried registry entry**: the empty vector of capacity `c`. -/
theorem vecAt_new {e c : Nat} {d : DataMem} {v p : BitVec 64} (hp0 : p ≠ 0) (hlv : live d p = some (c * e))
    (hmap : Mapped d p (c * e)) (hnw : NoWrap p (c * e)) (hg : Apart p (c * e) base size)
    (hv : Apart p (c * e) v 24) (hfit : c * e < 2 ^ 63) (hc : c < 2 ^ 64) (h0 : word d v = BitVec.ofNat 64 c)
    (h1 : word d (v + BitVec.ofNat 64 8) = p) (h2 : word d (v + BitVec.ofNat 64 16) = 0) :
    VecAt d v e ∧ capAt d v = c ∧ ptrAt d v = p ∧ lenAt d v = 0 := by
  have hcap : capAt d v = c := by unfold capAt; rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hlen : lenAt d v = 0 := by unfold lenAt; rw [h2]; rfl
  refine ⟨⟨by rw [hlen]; exact Nat.zero_le _, by rw [hcap]; exact hfit, fun _ => ?_⟩, hcap, h1, hlen⟩
  rw [hcap, show ptrAt d v = p from h1]
  exact ⟨hp0, hlv, hmap, hnw, hg, hv⟩

end

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

/-- `At2H.heapWin` with outer ranges `allocO ++ J`. -/
theorem At2H.heapWinJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + c)
    (h0 : isH A 0 = false) {x : BitVec 64 × Nat} (hx : x ∈ A.H k g st.data) (hx0 : 0 < x.2) :
    Apart x.1 x.2 (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) := by
  have hr1 := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hx' : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr1, toNat_below (by omega), hF]
  have h1 := hA.hO x hx hx0 _ (List.mem_append_left _ (win_memO m0 fsz c))
  have h2 := hA.hout 0 _ _ hb0 h0 x hx
  unfold SepH at h2
  unfold Apart at h1 h2 ⊢
  rw [hW] at h1
  rw [hx']
  omega

/-- **`free(p)` with outer ranges `allocO ++ J`**, `p` the block of `A`'s first heap range, live, not data memory at
the (possibly erased) entry: `B`'s heap `A`'s tail. -/
theorem At2H.freeJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : freeOk2H σ0 res resM A B S lim [] = true) (hfc : frameCall A.toCut S fsz = true) (h0 : isH A 0 = false)
    {x : BitVec 64} {n : Nat} (hx : (A.H k g st.data)[0]? = some (x, n)) (hn : 0 < n) (hdi : reg st1.data .rdi = x)
    (hlv : live st1.data.dmem x = some n) (hx0 : x ≠ 0)
    (hborn : ∀ i < n, m0.dmem.get? (x + BitVec.ofNat 64 i) = none)
    (hB : ∀ st2 : MachineState, FreePost st1.data st2.data →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
        (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hxm : ((x, n) : BitVec 64 × Nat) ∈ A.H k g st.data := List.mem_of_getElem? hx
  have hown : Owned st1.data x n := ⟨hlv, (hA.hmap _ hxm).of_kept (hm.kept hA.wf), hA.hnw _ hxm,
    hA.hO _ hxm hn _ (List.mem_append_left _ (reg_memO m0 fsz c)),
    At2H.heapWinJ hA hw hm hfc (K := stack) (by omega) h0 hxm hn⟩
  refine At2H.callFree hA hm hpc hfree ⟨⟨hK0, hWm, hWn, hWg, hdf⟩, .inr ⟨n, by rw [hdi]; exact hown⟩⟩ hi hok
    hx fun st2 hq => ?_
  obtain ⟨hal, hP⟩ := hB st2 hq
  obtain ⟨-, hq2⟩ := hq
  rw [hdi] at hq2
  obtain ⟨hnone, -, -, hfr, hsv⟩ := hq2 n hlv hx0
  refine ⟨⟨hfr.mono fun a ha => ?_, hsv.1, hsv.2.1, hsv.2.2, hnone, hborn⟩, hal, hP⟩
  rcases ha with ha | ha | ha
  · exact .inr (.inr ha)
  · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), ha⟩)
  · obtain ⟨o, ho, h⟩ := hWo a ha
    exact .inr (.inl ⟨o, List.mem_append_left _ ho, h⟩)

end

end

end X86.Auto
