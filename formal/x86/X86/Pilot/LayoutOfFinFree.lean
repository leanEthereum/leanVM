module

public import X86.Pilot.LayoutOfFinPKit
public import X86.Pilot.RustAlloc
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the placements' `Vec` and the first `free`

Past the loop (463): the placements' header stored at frame 240, the offsets' block freed (`stepD463`, to `D473`).
`DB` through a walk that writes only the return address (`DB.walk`) and through a `free` of a block apart from the
placements' (`DB.free`); two blocks apart are distinct (`ne_of_apart`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

theorem ne_of_apart {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (hn : 0 < n) (hn' : 0 < n') : b ≠ a :=
  fun e => by unfold Apart at h; rw [e] at h; omega

variable [XHostV] [AllocModel]

/-- **`DB` through a walk** writing only the return address's slot. -/
theorem DB.walk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {pb : BitVec 64} {st st1 : MachineState}
    (hb : DB m d0 pb st) {S : SState} {ret : BitVec 64}
    (hm1 : Match (Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) ret) S st1.data)
    (hwf : (Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) ret).WF) (hww : writesWithin S [(0, 8, 16)] = true)
    (hrbx : reg st1.data .rbx = reg st.data .rbx) : DB m d0 pb st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 := hb.ke.k0
  have f1 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hmiss : ∀ i < 2528, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Fb m).toNat + x.2.1 ≤ (pb + BitVec.ofNat 64 i).toNat ∧ (pb + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun i hi => lim_miss hpre hk0 (by decide) (hb.pf0 i hi)
  have w1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => f1.word fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
    subst hx'; dsimp only at a b; omega
  have hl1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    subst hp'; dsimp only at a b; omega
  exact ⟨KE.walkR hpre hb.ke rfl hm1 hwf hww (by decide) (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide)),
    hb.pf0, fun i hi => by rw [f1 _ (hmiss i hi)]; exact hb.pmap i hi, (hl1 pb).trans hb.plv, hb.pne, hb.pnw, hb.prg,
    hb.pw.keep f1 (by decide) hmiss, (w1 16 (by omega)).trans hb.w16, (w1 248 (by omega)).trans hb.w248,
    (w1 256 (by omega)).trans hb.w256, hrbx.trans hb.rbx⟩

/-- **`DB` through a `free`** of a block apart from the placements'. -/
theorem DB.free {m : MachineData} (hpre : Pre m) {d0 : DataMem} {pb : BitVec 64} {st1 st2 : MachineState}
    (hb : DB m d0 pb st1) (hke : KE m d0 st2) (hsp1 : rspOf st1.data = F m - 8#64) {b : BitVec 64} {n : Nat}
    (hfr : SameOutside st1.data.dmem st2.data.dmem (FX b n st1))
    (hfw : ∀ o, o + 8 ≤ 944 →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o))
    (hbn : NoWrap b n) (hpb : Apart pb 2528 b n) (hrbx : reg st2.data .rbx = reg st1.data .rbx)
    (hl : live st2.data.dmem pb = live st1.data.dmem pb) : DB m d0 pb st2 :=
  have hmiss := FX_fresh hpre hb.ke.k0 hsp1 hb.pf0 hb.pnw hb.prg hpb hbn
  ⟨hke, hb.pf0, fun i hi => by rw [hfr _ (hmiss i hi)]; exact hb.pmap i hi, hl.trans hb.plv, hb.pne, hb.pnw, hb.prg,
    hb.pw.keep hfr (by decide) hmiss, (hfw 16 (by omega)).trans hb.w16, (hfw 248 (by omega)).trans hb.w248,
    (hfw 256 (by omega)).trans hb.w256, hrbx.trans hb.rbx⟩

end

end X86.Pilot.LayoutOf
