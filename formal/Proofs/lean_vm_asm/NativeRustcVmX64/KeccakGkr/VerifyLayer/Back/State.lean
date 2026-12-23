module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Exit
public import NativeRustcVmX64.Transcript.Glue
public import Bridge.Elf.X64.Spec.Mem

/-! Frame operations shared by the two sumchecks and the last equality. The offsets count
from the outgoing return slot; from the caller's RSP they are eight bytes smaller. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Sumcheck (Ctx At)
open NativeRustcVm.Transcript (TStateAt tstateBytes off)

@[expose] public section

abbrev backLoc (m : MachineData) (o : Nat) : BitVec 64 := off (stackBelow m frameBytes) o
abbrev Local (m : MachineData) (o n : Nat) : BitVec 64 → Prop := InRange (backLoc m o) n

end

public section

variable {m0 : MachineData}

/-- The state with its PC identified by a branch or call. -/
theorem back_at_pc [Host] {R : MachineState → Prop} {st : MachineState} {x : Int64}
    (h : st.pc = x) (hR : Eventually (step1 Host.exe) R ⟨st.data, x⟩) :
    Eventually (step1 Host.exe) R st := by
  cases st
  cases h
  exact hR

/-- A frame slice with a nonempty first byte is non-wrapping. -/
theorem back_noWrap (g : Geo m0) {o n : Nat} (ho : o < 3928) (hn : o + n ≤ 3928) :
    NoWrap (backLoc m0 o) n := by
  have := g.top
  have := g.hN
  unfold NoWrap
  rw [g.fa ho]
  omega

/-- Containment of frame slices by their byte offsets. -/
theorem back_sub (g : Geo m0) {i j n l : Nat} (hi : i < 3928) (hj : j < 3928)
    (hij : j ≤ i) (hn : i + n ≤ j + l) (hl : j + l ≤ 3928) {q : BitVec 64}
    (hq : Local m0 i n q) : Local m0 j l q := by
  change InRange (backLoc m0 i) n q at hq
  change InRange (backLoc m0 j) l q
  rw [Sym.inRange_iff (back_noWrap g hi (by omega)), g.fa hi] at hq
  rw [Sym.inRange_iff (back_noWrap g hj hl), g.fa hj]
  omega

/-- Disjoint frame slices as an `Apart` premise. -/
theorem back_apart (g : Geo m0) {i j n l : Nat} (hi : i < 3928) (hj : j < 3928)
    (hs : i + n ≤ j ∨ j + l ≤ i) : Apart (backLoc m0 i) n (backLoc m0 j) l := by
  unfold Apart
  rw [g.fa hi, g.fa hj]
  omega

/-- A concrete frame write misses the bytes of a different local. -/
theorem back_miss (g : Geo m0) {i j n l : Nat} (hi : i + n ≤ 3928) (hj : j + l ≤ 3928)
    (hs : i + n ≤ j ∨ j + l ≤ i) {q : BitVec 64} (hq : Local m0 i n q) : ¬Local m0 j l q := by
  change InRange (backLoc m0 i) n q at hq
  change ¬InRange (backLoc m0 j) l q
  by_cases hn : n = 0
  · subst n; unfold InRange at hq; omega
  by_cases hl : l = 0
  · subst l; unfold InRange; omega
  rw [Sym.inRange_iff (back_noWrap g (by omega) hi), g.fa (by omega)] at hq
  rw [Sym.inRange_iff (back_noWrap g (by omega) hj), g.fa (by omega)]
  omega

/-- Typed cubic data from a byte-preserving frame step. -/
theorem FrSame.ew {d d' : DataMem} {o : Nat} (h : FrSame m0 d d' o 24) {x : EW}
    (hx : NativeRustcVm.EWAt d (backLoc m0 o) x) : NativeRustcVm.EWAt d' (backLoc m0 o) x :=
  h.bytes hx (by simp [NativeRustcVm.length_ewBytes])

/-- The count and entries of a cubic buffer remain readable across an unrelated write. -/
theorem FrSame.buf {d d' : DataMem} {o cap : Nat} {xs : List EW}
    (h : FrSame m0 d d' o (8 + 24 * cap))
    (hx : NativeRustcVm.BufEWAt d (backLoc m0 o) cap xs) :
    NativeRustcVm.BufEWAt d' (backLoc m0 o) cap xs := by
  refine ⟨hx.1, (h.sub (n' := 8) le_rfl (by omega)).word hx.2.1 (by native_decide), ?_⟩
  have he := hx.2.2
  change NativeRustcVm.EWsAt _ (off (backLoc m0 o) 8) _ at he ⊢
  rw [NativeRustcVm.Transcript.off_off] at he ⊢
  exact (h.sub (o' := o + 8) (n' := 24 * cap) (by omega) (by omega)).ews he (by have := hx.1; omega)

/-- A word from the fixed frame region of a block. -/
theorem back_load {d : MachineData} {ex : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {o : Nat} {w : UInt64} (h : NativeRustcVm.WordAt d.dmem (backLoc m0 o) w) :
    (envB m0 d ex vars ret).load 0 o 8 = w.toBitVec :=
  load_ofMachine (r := 0) rfl h

variable [Labels] in
/-- A word written in the fixed frame region of a block. -/
theorem back_store {d d' : MachineData} {ex : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (envB m0 d ex vars ret) S d')
    {o : Nat} (ho : o + 8 ≤ 3928) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)) :
    NativeRustcVm.WordAt d'.dmem (backLoc m0 o) (UInt64.ofBitVec (v.eval (envB m0 d ex vars ret))) :=
  wordAt_write hm (r := 0) rfl ho hw

/-- A body block whose memory is entirely in the fixed frame. -/
theorem back_block [Host] (g : Geo m0) (hS : StackOk m0 verifyLayerStack)
    {W : BitVec 64 → Prop} {d : MachineData} (hb : Body m0 W 8 d)
    {ds : List Directive} {i o : Nat} {S' : SState} {x : Exit}
    (hk : ds.IsInfixAt Host.prog i) (hrun : exec ds bodyS = some (S', x))
    (hmid : MidOk frameBytes o slots S' = true) (hmem : S'.mem.all (fun w ↦ w.r == 0) = true)
    {R : MachineState → Prop}
    (cont : ∀ st, Match (envB m0 d [] (fun _ ↦ 0) (Host.addrOf (i + ds.length)).toBitVec) S' st.data →
      PcOk (envB m0 d [] (fun _ ↦ 0) (Host.addrOf (i + ds.length)).toBitVec)
        x (Host.addrOf (i + ds.length)) st → Body m0 W o st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf i⟩ := by
  refine hb.blk g (wf0 hS hb) hk hrun (fun _ _ ↦ rfl) ?_ hmid (hex0 hmem)
    fun st hm hpc hb' _ ↦ cont st hm hpc hb'
  exact match_ofMachine ⟨rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial trivial

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}

/-- Callees may write the transcript and the scratch used for slice factors. -/
theorem front_outs (hpre : VerifyLayerPre a s c m0) : ∀ q, wFront m0 q → outs m0 q := by
  intro q hq
  rcases hq with h | h
  · exact .inl h
  · refine .inr (.inr ?_)
    have g := geo_of hpre
    have hs := g.hs
    have hbase := g.sa (o := 38400) (by native_decide)
    change InRange (off (sA m0) 161280) 1536 q at h
    change InRange (off (sA m0) 38400) 124416 q
    have he := g.sa (o := 161280) (by native_decide)
    rw [Sym.inRange_iff (by rw [he]; omega), he] at h
    rw [Sym.inRange_iff (by rw [hbase]; omega), hbase]
    omega

/-- The call target's return slot is at offset zero. Use the context's local-output rule
without adding an obligation on the original caller. -/
theorem back_out (hpre : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m0 q) {d : MachineData} (hb : Body m0 W 0 d) {N o n : Nat}
    (hN : 3920 + N ≤ verifyLayerStack) (ho : 8 ≤ o) (hn : o + n ≤ 3920) :
    OutOk d (tA m0) a (backLoc m0 o) n N :=
  (ctx hpre (F := 3920) (by native_decide)).outOk_frame (hb.at_ hpre hW (by native_decide)) hN ho hn

/-- The permitted writes of a call are either a claimed output or a range of locals. -/
theorem Body.backCall (hpre : VerifyLayerPre a s c m0) {W X : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m0 q) {N : Nat} (hN : 3920 + N ≤ verifyLayerStack)
    {mc d : MachineData} (hb : Body m0 W 0 mc) (hs : Saved mc d)
    (hsp : rspOf d = rspOf mc + 8#64)
    (hso : SameOutside mc.dmem d.dmem (fun q ↦ InRange (stackBelow mc N) N q ∨ X q))
    (hX : ∀ q, X q → W q ∨ Local m0 8 3864 q) : Body m0 W 8 d :=
  hb.call (geo_of hpre) hW (by native_decide) hs hsp (by rw [stack_eq] at hN; simpa using hN) hso hX

/-- A local is inside the function's stack. -/
theorem back_stack (hpre : VerifyLayerPre a s c m0) {o n : Nat} (h : o + n ≤ 3920)
    {q : BitVec 64} (hq : Local m0 o n q) : InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q :=
  ((geo_of hpre).frame_chg (W := fun _ ↦ False) (inRange_of_off (by
    show (stackBelow m0 frameBytes).toNat + 3920 ≤ 2 ^ 64
    rw [(geo_of hpre).fbN]
    have := (geo_of hpre).top
    omega) h hq)).elim id False.elim

/-- An indirect call reads the unchanged ordinary-memory GOT slot. -/
theorem back_got_env (hpre : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m0 q) {d : MachineData} (hb : Body m0 W 8 d)
    {l : Label} (hl : l ∈ ["memcpy", "memset"]) {ret : BitVec 64} :
    (envB m0 d [(gotAddr l, 8)] (fun _ ↦ 0) ret).WF ∧
      Match (envB m0 d [(gotAddr l, 8)] (fun _ ↦ 0) ret) (gotS 8 l) d := by
  have hs := pre_stack hpre
  have hg := (pre_got hpre).1 l hl
  have hap := apart_frame hg.2.2.1 hs.1 (by decide : frameBytes ≤ verifyLayerStack)
  have hx : NativeRustcVm.Mapped m0.dmem (gotAddr l) 8 := (pre_got hpre).mapped hl
  refine ⟨wf1 hs hb (x := (gotAddr l, 8)) (NativeRustcVm.Transcript.Mapped.keeps hx hb.fr.kept)
    hg.2.1 hap.symm, ?_⟩
  have hm := match_ofMachine (m := d) (regions := [(stackBelow m0 frameBytes, 3928), (gotAddr l, 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [3928, 8]) (known := [(.rsp, .ptr 0 8)])
    (labels := []) (bounds := []) (aliases := [(.gotSlot l, 1, 0)])
    ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l)
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using
    (hb.got_bytes hpre hW l hl i hi).trans ((pre_got hpre).byte hl hi)

/-- A write confined to a local leaves the transcript unchanged. -/
theorem back_tape_local (hpre : VerifyLayerPre a s c m0) {d d' : DataMem} {o n : Nat}
    (hn : o + n ≤ 3920) (hk : Kept d d') (hs : SameOutside d d' (Local m0 o n))
    {s' : TState} (ht : TStateAt d (tA m0) a s') : TStateAt d' (tA m0) a s' :=
  ht.frame hk (fun _ hq ↦ (ctx hpre (F := 3920) (by native_decide)).stack_not_t (back_stack hpre hn hq)) hs

/-- A frame-only block leaves the transcript and its external bytes intact. -/
theorem back_tape_blk (hpre : VerifyLayerPre a s c m0) {d d' : MachineData}
    {ex : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (envB m0 d ex vars ret).WF) (hm : Match (envB m0 d ex vars ret) S d')
    (hbr : belowRet frameBytes S = true) (hmem : S.mem.all (fun w ↦ w.r == 0) = true)
    {s' : TState} (ht : TStateAt d.dmem (tA m0) a s') : TStateAt d'.dmem (tA m0) a s' :=
  ht.frame (hm.kept hwf) (fun _ hw ↦ (ctx hpre (F := 3920) (by native_decide)).stack_not_t
    ((written_chg (W := fun _ ↦ False) (geo_of hpre) hbr (hex0 hmem) hw).elim id False.elim))
    (hm.sameOutside hwf)

/-- Both sumchecks use the same return option, with caller-local challenge slots and claim. -/
theorem back_scOk (hpre : VerifyLayerPre a s c m0) {ss : TState} {d : MachineData}
    (hb : Body m0 (wFront m0) 0 d) (ht : TStateAt d.dmem (tA m0) a ss)
    {count N slotsOff claimOff n : Nat} (hN : 3920 + N ≤ verifyLayerStack)
    (hcount : 2 ≤ count) (hmax : count ≤ maxCount) (hs : 8 ≤ slotsOff) (hc : 8 ≤ claimOff)
    (hs' : slotsOff + 24 * n ≤ 3920) (hc' : claimOff + 24 ≤ 3920)
    (hap : 608 ≤ slotsOff ∨ slotsOff + 24 * n ≤ 576) (hclaim : reg d .rdx = backLoc m0 claimOff) :
    SumcheckOk a ss d (tA m0) (backLoc m0 576) (backLoc m0 slotsOff) count n N := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hat := hb.at_ hpre hW (by native_decide)
  refine ⟨cx.stackOk hat hN, cx.rcAt hat hN, ht, cx.tstateOk hat hN, hcount, hmax,
    back_out hpre hW hb hN (by native_decide) (by native_decide), back_out hpre hW hb hN hs hs',
    back_apart g (by native_decide) (by omega) hap, ?_⟩
  rw [hclaim]
  have hm : (["memcpy"] : List Label).Sublist ["memcpy", "memset"] := by native_decide
  apply GotAt.symbols (hs := hm)
  apply hb.got hpre hW (by native_decide) (by rw [← stack_eq]; omega)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have hs0 : (stackBelow m0 5240).toNat = (rspOf m0).toNat - 5240 := g.sbN
  have hf0 := g.fa (o := 576) (by native_decide)
  have hf1 := g.fa (o := slotsOff) (by omega)
  have hf2 := g.fa (o := claimOff) (by omega)
  have hN0 := g.hN
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(tA m0, tstateBytes), by simp [gotAreas], le_rfl, le_rfl⟩
  · exact ⟨(a.addr, a.size), by simp [gotAreas], le_rfl, le_rfl⟩
  · refine ⟨_, List.mem_cons_self, ?_, ?_⟩ <;> simp only [stack_eq, hs0, hf0] <;> omega
  · refine ⟨_, List.mem_cons_self, ?_, ?_⟩ <;> simp only [stack_eq, hs0, hf1] <;> omega
  · refine ⟨_, List.mem_cons_self, ?_, ?_⟩ <;> simp only [stack_eq, hs0, hf2] <;> omega
  · exact ⟨(rcAddr, 192), by simp [gotAreas], le_rfl, le_rfl⟩

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
/-- The callee writes only its stack and a local buffer. -/
theorem back_memset [Host] (hpre : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m0 q)
    (hms : Spec (Labels.label "memset") MemsetPre MemsetPost)
    {st : MachineState} {env : Env} {next : Int64} (hpc : PcOk env (.call "memset") next st)
    (hb : Body m0 W 0 st.data) {o n : Nat} (ho : 8 ≤ o) (hl : o + n ≤ 3872)
    (hp : reg st.data .rdi = backLoc m0 o) (hn : (reg st.data .rdx).toNat = n)
    {R : MachineState → Prop}
    (cont : ∀ d, Body m0 W 8 d → Saved st.data d →
      SameOutside st.data.dmem d.dmem (Local m0 o n) → Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have g := geo_of hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hat := hb.at_ hpre hW (by native_decide)
  have hpre' : MemsetPre st.data := by
    unfold MemsetPre
    rw [hp, hn]
    have hm := back_out hpre hW hb (N := 0) (o := o) (n := n) (by native_decide) ho (by omega)
    exact ⟨cx.stackOk hat (by native_decide), hm.1, hm.2.1, by simpa [stackBelow] using hm.2.2.2.2.1⟩
  refine call_then hpc hms hpre' fun st' hpc' hsp hq ↦ ?_
  obtain ⟨-, -, hso, hsv⟩ := hq
  rw [hp, hn] at hso
  have hb' := hb.backCall hpre hW (N := 0) (by native_decide) hsv hsp
    (NativeRustcVm.SameOutside.mono hso fun _ h ↦ .inr h)
    (fun _ h ↦ .inr (back_sub g (by omega) (by native_decide) ho (by omega) (by native_decide) h))
  exact back_at_pc hpc' (cont st'.data hb' hsv hso)

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
