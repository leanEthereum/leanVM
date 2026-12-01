module

public import X86.Cfg.PoolSegs
public import X86.Cfg.PoolSegD1
public import X86.Cfg.PoolSegD2
public import X86.Cfg.PoolSegD7
public import X86.Cfg.PoolSegD10
public import X86.Cfg.PoolSegW1
public import X86.Cfg.PoolSegW2
public import X86.Cfg.PoolSegW3
public import X86.Cfg.PoolSegW4
public import X86.Cfg.PoolSegW7
public import X86.Cfg.PoolSegW15
public import X86.Cfg.PoolSegW19
public import X86.Cfg.PoolSegImage

/-!
# The pool's segments, all of them

`poolSegs`: `PoolSegs c` from the dispatch's context (`CtxOk`), the placements of `dispatch`, `worker_main` and
`start`, `IN_TASK` in the TLS block, and the image's immediates (`SegImg`). `poolSegs_bin`: the same for the ingested
program, from the statics at their addresses in the binary and the program's labels below `2^32`.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **The pool's segments.** -/
theorem poolSegs {c : Ctx} (hc : CtxOk c) (hpd : Placed X86.Code.F.Stable_parallel_dispatch_b14088d6.code c.kd)
    (hpw : Placed X86.Code.F.Stable_parallel_worker_main_b52f9916.code c.kw)
    (hps : Placed X86.Code.F.Spawn_start_32824ac5.code c.ks)
    (itIn : ∀ fs, InRange (fs - BitVec.ofNat 64 c.img.length) c.img.length (inTaskOf fs)) (hi : SegImg) :
    PoolSegs c where
  dStart := seg_dStart hc hpd
  dEntry := seg_dEntry hc hpd
  dInline0 := seg_dInline0 hc hpd
  dInlineEnd := seg_dInlineEnd hc hpd
  dLockAcq := fun hT ↦ seg_dLockAcq hc hT hpd
  dStarted := seg_dStarted hc hpd
  dSpawn0 := seg_dSpawn0 hc hpd
  dAttr := fun k q hkT ↦ seg_dAttr hc hpd hi k q hkT
  dCreate := seg_dCreate hc hpd
  dSetStarted := seg_dSetStarted hc hpd
  dPubStore := fun hT ↦ seg_dPubStore hc hpd hT
  dWakeCheck := seg_dWakeCheck hc hpd hi
  dWake := seg_dWake hc hpd
  dCtr := fun hT ↦ seg_dCtr hc hpd hT
  dClaim := seg_dClaim hc hpd
  dSpin := seg_dSpin hc hpd
  dCheck := seg_dCheck hc hpd hi
  dWait := seg_dWait hc hpd
  dPanic := seg_dPanic hc hpd
  dUnlock := seg_dUnlock hc hpd
  wBoot := fun d q s hg hm hnw hit ↦ by
    letI : XHost := xhOf ‹_›
    exact seg_wBoot hc.stk80 hpw hps d q s hg hm hnw hit (Or.inr (itIn d.fs))
  wSpin := seg_wSpin hc.stk80 hpw
  wCheck := seg_wCheck hc.stk80 hpw
  wInc := fun d pub w s h1 h2 h3 hm hnw hit ↦ seg_wInc hc.stk80 hpw d pub w s h1 h2 h3 hm hnw hit hi
  wDec := seg_wDec hc.stk80 hpw
  wCtr := fun hT ↦ seg_wCtr hc hT hpw
  wClaim := seg_wClaim hc hpw
  wFin := fun d pub w rn s h1 h2 h3 hz hm hnw hit ↦ seg_wFin hc hpw d pub w rn s h1 h2 h3 hz hm hnw hit hi
  wWake := seg_wWake hc.stk80 hpw

/-- **The pool's segments of the ingested program**, its placements the functions' offsets. -/
theorem poolSegs_bin (h : Host.prog = X86.Code.prog) {c : Ctx} (hc : CtxOk c)
    (hkd : c.kd = X86.Code.F.Stable_parallel_dispatch_b14088d6.offset)
    (hkw : c.kw = X86.Code.F.Stable_parallel_worker_main_b52f9916.offset)
    (hks : c.ks = X86.Code.F.Spawn_start_32824ac5.offset)
    (itIn : ∀ fs, InRange (fs - BitVec.ofNat 64 c.img.length) c.img.length (inTaskOf fs))
    (hst : X86.Code.statics.AtBinary)
    (hlow : ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32) :
    PoolSegs c :=
  poolSegs hc (hkd ▸ X86.Code.F.Stable_parallel_dispatch_b14088d6.placed h)
    (hkw ▸ X86.Code.F.Stable_parallel_worker_main_b52f9916.placed h) (hks ▸ X86.Code.F.Spawn_start_32824ac5.placed h)
    itIn (segImg_bin h hst hlow)

end

end X86.Conc.Rel
