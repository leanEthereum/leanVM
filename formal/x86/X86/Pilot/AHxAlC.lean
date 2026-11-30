module

public import X86.Pilot.AHxAl

/-!
# `cpu::execute::alloc`'s precondition through writes in the window

`pre_congr`: a machine with `alloc`'s argument registers and RSP, its data memory changed only in the window, meets
the precondition when the first does (a caller's frame writes, a tail call's pops).
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

/-- `alloc`'s argument registers and RSP agree. -/
structure SameArgs (m m' : MachineData) : Prop where
  rdi : reg m' .rdi = reg m .rdi
  rsi : reg m' .rsi = reg m .rsi
  rdx : reg m' .rdx = reg m .rdx
  rcx : reg m' .rcx = reg m .rcx
  r8 : reg m' .r8 = reg m .r8
  r9 : reg m' .r9 = reg m .r9
  rsp : rspOf m' = rspOf m
  df : m'.df = m.df

variable [AllocModel]

/-- `MemAt` for a machine with the same RSP, data memory and DF. -/
theorem memAt_congr {n : Nat} {m m' : MachineData} {M : BitVec 64} (h : MemAt n m M) (hr : rspOf m' = rspOf m)
    (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df) : MemAt n m' M := by
  obtain ⟨⟨sp, wMap, wNw, wG, df⟩, inv, hMap, hNw, hW, hG, win, hdr, al⟩ := h
  have eW : W n m' = W n m := by unfold W; rw [hr]
  exact ⟨⟨by rw [hr]; exact sp, by rw [eW, hd]; exact wMap, by rw [eW]; exact wNw, by rw [eW]; exact wG,
    by rw [hdf]; exact df⟩, by rw [hd]; exact inv, by rw [hd]; exact hMap, hNw, by rw [eW]; exact hW, hG,
    by rw [hd, eW]; exact win, by rw [hd]; exact hdr, by rw [hr]; exact al⟩

/-- **`alloc`'s precondition** through writes in the window, the arguments kept. -/
theorem pre_congr {m m' : MachineData} (hp : Pre m) (ha : SameArgs m m')
    (hf : SameOutside m.dmem m'.dmem (WinN N m)) (hk : Kept m.dmem m'.dmem) : Pre m' := by
  obtain ⟨gs, -, -, el, epw, ecl, eil⟩ := gs0 hp (d := m'.dmem) (hf.mono fun q h => .inl h) hk
  have eM : MOf m' = MOf m := ha.rdi
  have eG : gOf m' = gOf m := ha.rsi
  have eP : pOf m' = pOf m := ha.rdx
  have eW : W N m' = W N m := by unfold W; rw [ha.rsp]
  have slotK : ∀ i < 4, m'.dmem.get? (pOf m + BitVec.ofNat 64 i) = m.dmem.get? (pOf m + BitVec.ofNat 64 i) :=
    fun i hi => hf _ (slot_notWin hp hi)
  have ebA : bA m' = bA m := by unfold bA; rw [eP, wordN_congr slotK]
  have eclA : clA m' = clA m := by unfold clA fpA ptA; rw [ha.rcx, ha.r8]
  have enfA : nfA m' = nfA m := by unfold nfA szA; rw [ebA, ha.r9]
  have emA : mA m' = mA m := by unfold mA; rw [ebA, enfA, eM, gs.mo]
  have epv : pv m' = pv m := by
    unfold pv
    rw [eG, ebA, el]
    exact AHxCa.powM_congr (fun j hj => epw j (Nat.lt_of_lt_of_le hj hp.gp.lenle))
      (Nat.lt_of_lt_of_le (by decide) hp.gp.len1) _
  have exv : xv m' = xv m := by unfold xv; rw [epv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [eP]; exact hp.pN, ?_, by rw [eP]; exact hp.pG,
    by rw [eP, eM]; exact hp.pH,
    by rw [eP, eG]; exact hp.pS, ?_, ?_⟩
  · rw [eM]; exact memAt_congr gs.mem ha.rsp rfl ha.df
  · rw [eG]; exact gs.gp
  · rw [eG, eW]; exact gs.aw
  · rw [eG, ecl]; exact hp.cl
  · rw [eG, eil]; exact hp.il
  · rw [eG, eM]; exact gs.sep
  · rw [eP]; exact gs.pM
  · rw [eP, eW]; exact hp.pW
  · rw [eP, eM, eG]; exact gs.pX
  · rw [eclA, enfA, emA, exv]; exact hp.fit

end

end X86.Pilot.AHxAl
