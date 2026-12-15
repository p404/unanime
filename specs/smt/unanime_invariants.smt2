; Unbounded decidable QF_LIA SMT-LIB2 safety proof for Unanime arithmetic, quorum,
; and LeaseGuard Mode A/B non-overlap invariants.
; Cross-checked on BOTH Z3 and cvc5 (`--expect unsat`).
; Mirror note: encodes exact mathematical formulas from `unanime-kernel/src/{machine,types}.rs`
; (`MAX_PEERS = 7`, unbounded terms/timestamps/cluster sizes) and `unanime-storage/src/superblock.rs`.

(set-logic QF_LIA)

; --- P1: Disjoint Term Ownership for ALL N in 1..=MAX_PEERS (7), ALL base_a, base_b >= 0 ---
(declare-const N Int)
(declare-const a Int)
(declare-const b Int)
(declare-const base_a Int)
(declare-const base_b Int)
(declare-const qa Int)
(declare-const ra Int)
(declare-const qb Int)
(declare-const rb Int)
(declare-const ta Int)
(declare-const tb Int)

(define-fun step_owned ((base Int) (rem Int) (target_rem Int) (n Int)) Int
  (ite (<= rem target_rem)
       (+ (+ base 1) (- target_rem rem))
       (+ (+ base 1) (- n (- rem target_rem)))))

; Linear multiplication `q * N` for `N in 1..=7`
(define-fun mul_n ((q Int) (n Int)) Int
  (ite (= n 1) q
  (ite (= n 2) (* 2 q)
  (ite (= n 3) (* 3 q)
  (ite (= n 4) (* 4 q)
  (ite (= n 5) (* 5 q)
  (ite (= n 6) (* 6 q)
               (* 7 q))))))))

; --- P5 & P7: Unbounded Quorum & CTRL nack_quorum Overlap (ALL Nq >= 1) ---
(declare-const Nq Int)
(declare-const half_Nq Int)
(declare-const Q_commit Int)
(declare-const Q_nack Int)

; --- P6: Unbounded LeaseGuard Mode A (Bounded Uncertainty) & Mode B (Local Monotonic) Non-Overlap ---
(declare-const delta Int)
(declare-const eps Int)
(declare-const t_commit Int)
(declare-const ts_e Int)
(declare-const ts_l Int)
(declare-const t_read Int)
(declare-const r_e Int)
(declare-const r_l Int)
(declare-const t_new_commit Int)
(declare-const c_e Int)
(declare-const c_l Int)
(declare-const dt_old Int)
(declare-const dt_new Int)
(declare-const dL_old Int)
(declare-const dL_new Int)

; Negation of conjunction of ALL 5 invariants (unsat <=> ALL 5 hold universally!)
(assert
  (or
    ; Violation 1: Two distinct voters produce the SAME owned term or fail monotonicity!
    (and (<= 1 N) (<= N 7)
         (<= 1 a) (<= a N) (<= 1 b) (<= b N) (not (= a b))
         (>= base_a 0) (>= base_b 0)
         (= base_a (+ (mul_n qa N) ra)) (<= 0 ra) (< ra N)
         (= base_b (+ (mul_n qb N) rb)) (<= 0 rb) (< rb N)
         (= ta (step_owned base_a ra (- a 1) N))
         (= tb (step_owned base_b rb (- b 1) N))
         (or (<= ta base_a) (<= tb base_b) (= ta tb)))

    ; Violation 2: CTRL nack_quorum fails strict overlap with commit quorum (unbounded Nq >= 1)!
    (and (>= Nq 1)
         (<= (* 2 half_Nq) Nq) (< Nq (* 2 (+ half_Nq 1)))
         (= Q_commit (+ half_Nq 1))
         (= Q_nack (+ (- Nq Q_commit) 1))
         (<= (+ Q_commit Q_nack) Nq))

    ; Violation 3: 5-copy Superblock write quorum (4) + open quorum (2) fails overlap (> 5)!
    (<= (+ 4 2) 5)

    ; Violation 4: LeaseGuard Mode A old leader authorizes read at/after new leader commits!
    (and (> delta 0)
         (<= ts_e t_commit) (<= t_commit ts_l)
         (<= r_e t_read) (<= t_read r_l)
         (<= c_e t_new_commit) (<= t_new_commit c_l)
         (>= (+ ts_e delta) r_l)
         (< (+ ts_l delta) c_e)
         (>= t_read t_new_commit))

    ; Violation 5: LeaseGuard Mode B old leader authorizes read at/after new leader commits!
    (and (> delta eps) (>= eps 0)
         (>= dt_old 0) (>= dt_new 0)
         (>= (- (* 2 dL_old) (* 2 dt_old)) (- eps))
         (<= (- (* 2 dL_old) (* 2 dt_old)) eps)
         (>= (- (* 2 dL_new) (* 2 dt_new)) (- eps))
         (<= (- (* 2 dL_new) (* 2 dt_new)) eps)
         (< dL_old (- delta eps))
         (> dL_new (+ delta eps))
         (>= dt_old dt_new))))

(check-sat)
