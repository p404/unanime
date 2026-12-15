//! Kani discrimination negative control (`--expect violation`):
//! Verifies that dropping the `term - 1` stride alignment in `next_owned_term`
//! causes CBMC to catch same-term collisions between distinct voters!

#![no_std]

pub const fn buggy_next_owned_term(self_id: u16, base: u64, voter_count: usize) -> u64 {
    let _ = self_id;
    let _ = voter_count;
    base.saturating_add(1) // BUG: ignores disjoint voter stride!
}

#[cfg(kani)]
#[kani::proof]
fn kani_neg_disjoint_term_bug_caught() {
    let n: usize = 3;
    let a: u16 = 1;
    let b: u16 = 2;
    let base: u64 = kani::any();
    kani::assume(base < 100);
    let ta = buggy_next_owned_term(a, base, n);
    let tb = buggy_next_owned_term(b, base, n);
    assert!(ta != tb);
}
