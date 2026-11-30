module

public import X86.Auto.Frame
public import X86.Std.Win

/-!
# A callee's stack window, stated once (X86/Std adapter)

A callee's precondition asks for its stack: `K` bytes below its entry RSP and the return address, data memory, not
wrapping, apart from the inputs and the registry. `CallWin W N K m` says that window lies inside a stack range
`(W, N)` (data memory, not wrapping): a caller's contract states its own range once (`CallWin W N K₀ m₀` at its entry)
with everything apart from it (inputs, statics, the registry), and each call hands the callee the same range with a
smaller `K`:

- callee side, once per callee: `Pre.of_win : CallWin W N K m → (inputs apart from (W, N)) → … → Pre m`, from
  `CallWin.wmap`, `.wnw`, `.k`, `.apart`, `.stackOk`, `.reg`; its own calls take `CallWin.own` or `.down`.
- caller side, at a call leaf, generically: `CallWin.ofStack` (a callee inside the frame, `At2H.callStack`'s
  facts) and `CallWin.ofFresh` (below the frame, `At2H.callFresh`'s facts). No per-caller `gpreW`/`recPre`.
- allocator calls: `CallWin.alloc` gives `X86.RustStd.Within` for `StackRange.mallocPre`/`freePre`/….
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- **A callee's stack at `m`**: its `K` bytes below RSP and the return address inside the range `(W, N)`, which is
data memory and does not wrap. -/
structure CallWin (W : BitVec 64) (N K : Nat) (m : MachineData) : Prop where
  map : Mapped m.dmem W N
  nw : NoWrap W N
  lo : W.toNat + K ≤ (rspOf m).toNat
  hi : (rspOf m).toNat + 8 ≤ W.toNat + N

namespace CallWin

variable {W : BitVec 64} {N K : Nat} {m : MachineData}

theorem k (h : CallWin W N K m) : K ≤ (rspOf m).toNat := by have := h.lo; omega

/-- The window's base as a number. -/
theorem base (h : CallWin W N K m) : (rspOf m - BitVec.ofNat 64 K).toNat = (rspOf m).toNat - K := toNat_below h.k

/-- The window with the return address inside the range. -/
theorem within (h : CallWin W N K m) : Within (rspOf m - BitVec.ofNat 64 K) (K + 8) W N := by
  have := h.lo
  have := h.hi
  unfold Within
  rw [h.base]
  omega

theorem wnw (h : CallWin W N K m) : NoWrap (rspOf m - BitVec.ofNat 64 K) (K + 8) := nowrap_within h.within h.nw

theorem wmap (h : CallWin W N K m) : Mapped m.dmem (rspOf m - BitVec.ofNat 64 K) (K + 8) :=
  mapped_within h.within h.nw h.map

/-- Anything apart from the range is apart from the window. -/
theorem apart (h : CallWin W N K m) {x : BitVec 64} {n : Nat} (ha : Apart x n W N) :
    Apart x n (rspOf m - BitVec.ofNat 64 K) (K + 8) := (apart_within h.within ha.symm).symm

theorem apart' (h : CallWin W N K m) {x : BitVec 64} {n : Nat} (ha : Apart W N x n) :
    Apart (rspOf m - BitVec.ofNat 64 K) (K + 8) x n := apart_within h.within ha

/-- The window, apart from the registry if the range is. -/
theorem reg [AllocModel] (h : CallWin W N K m) (hg : Apart W N AllocModel.base AllocModel.size) :
    Apart (rspOf m - BitVec.ofNat 64 K) (K + 8) AllocModel.base AllocModel.size := h.apart' hg

theorem stackOk (h : CallWin W N K m) : StackOk m K := by
  have := h.hi
  have := h.lo
  have hn := h.nw
  unfold NoWrap at hn
  exact ⟨h.k, by omega, h.wmap⟩

/-- A smaller window. -/
theorem sub (h : CallWin W N K m) {K' : Nat} (hK : K' ≤ K) : CallWin W N K' m :=
  ⟨h.map, h.nw, by have := h.lo; omega, h.hi⟩

/-- The callee's own window as its range. -/
theorem own (h : CallWin W N K m) : CallWin (rspOf m - BitVec.ofNat 64 K) (K + 8) K m :=
  ⟨h.wmap, h.wnw, by rw [h.base]; have := h.k; omega, by rw [h.base]; have := h.k; omega⟩

/-- **Further down**: at a later state `d` of the callee (data memory kept), a window of `K'` bytes below `d`'s RSP
still inside the range. -/
theorem down (h : CallWin W N K m) {d : MachineData} (hk : Kept m.dmem d.dmem) {K' : Nat}
    (hlo : W.toNat + K' ≤ (rspOf d).toNat) (hhi : (rspOf d).toNat + 8 ≤ W.toNat + N) : CallWin W N K' d :=
  ⟨h.map.of_kept hk, h.nw, hlo, hhi⟩

/-- An allocator call's window, as `StackRange`'s `Within`. -/
theorem alloc [AllocModel] (h : CallWin W N K m) (hK : AllocModel.stack ≤ K) : RustStd.Within W N m :=
  ⟨by have := h.lo; omega, h.hi⟩

/-- The range for the allocator's calls, apart from the registry. -/
theorem range [AllocModel] (h : CallWin W N K m) (hg : Apart W N AllocModel.base AllocModel.size) :
    RustStd.StackRange m.dmem W N :=
  ⟨h.map, h.nw, hg⟩

/-- **A callee inside the caller's frame** (`At2H.callStack`'s facts at the call): the caller's range at its entry
`m0` holds its frame. -/
theorem ofStack {m0 d : MachineData} {K0 fsz : Nat} (h0 : CallWin W N K0 m0) (hf : fsz ≤ K0)
    (hk : Kept m0.dmem d.dmem) (h1 : K ≤ (rspOf d).toNat)
    (hw : Within (rspOf d - BitVec.ofNat 64 K) (K + 8) (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8)) :
    CallWin W N K d := by
  have := h0.lo
  have := h0.hi
  unfold Within at hw
  rw [toNat_below h1, toNat_below (by omega)] at hw
  exact h0.down hk (by omega) (by omega)

/-- **A callee below the caller's frame** (`At2H.callFresh`'s facts at the call: RSP at the frame's base): the
caller's range at its entry `m0` holds the frame and the callee's window. -/
theorem ofFresh {m0 d : MachineData} {K0 fsz : Nat} (h0 : CallWin W N K0 m0) (hf : fsz + K ≤ K0)
    (hk : Kept m0.dmem d.dmem) (hsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) : CallWin W N K d := by
  have := h0.lo
  have := h0.hi
  have e : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hsp, toNat_below (by omega)]
  exact h0.down hk (by omega) (by omega)

/-- The caller's range at its entry from an `AllocWin` (its window `c` and frame), for `ofFresh`. -/
theorem ofAllocWin [AllocModel] {m0 : MachineData} {fsz c : Nat} (hw : AllocWin m0 fsz c)
    (hmf : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8)) :
    CallWin (winBase m0 fsz c) (AllocModel.stack + c + fsz + 8) (AllocModel.stack + c + fsz) m0 := by
  obtain ⟨hW, hF⟩ := hw.nat
  have := hw.sp
  have hn := hw.nw
  unfold NoWrap at hn
  refine ⟨fun i hi => ?_, hw.nw, by omega, by omega⟩
  by_cases hi' : i < AllocModel.stack + c
  · exact hw.map i hi'
  · rw [addr_eq (b := rspOf m0 - BitVec.ofNat 64 fsz) (j := i - (AllocModel.stack + c)) (by omega) (by omega)]
    exact hmf _ (by omega)

end CallWin

end

end X86.Auto
