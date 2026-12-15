; Discrimination negative control (`--expect sat`): weakens LeaseGuard Mode B by removing
; `drift_epsilon` from the read/commit guard -> MUST find a concrete stale-read countermodel!
(set-logic QF_LIA)

(declare-const delta Int)
(declare-const eps Int)
(declare-const dt_old Int)
(declare-const dt_new Int)
(declare-const dL_old Int)
(declare-const dL_new Int)

(assert (> delta 10))
(assert (= eps 4))
(assert (>= dt_old 0))
(assert (>= dt_new 0))
; Bounded clock drift +/- eps/2 on each node (up to eps total relative skew)
(assert (>= (- (* 2 dL_old) (* 2 dt_old)) (- eps)))
(assert (<= (- (* 2 dL_old) (* 2 dt_old)) eps))
(assert (>= (- (* 2 dL_new) (* 2 dt_new)) (- eps)))
(assert (<= (- (* 2 dL_new) (* 2 dt_new)) eps))
; BUGGY Mode B guards omitting drift_epsilon:
(assert (< dL_old delta))
(assert (> dL_new delta))
; Stale read occurs AFTER new leader commits!
(assert (>= dt_old dt_new))

(check-sat)
(get-model)
