// Copyright © 2023-2026 Andrea Corbellini and contributors
// SPDX-License-Identifier: BSD-3-Clause

#![cfg(kani)]

fn reference_add_mod(x: usize, y: usize, m: usize) -> usize {
    assert!(usize::BITS < u128::BITS);

    let x = x as u128;
    let y = y as u128;
    let m = m as u128;

    let r = (x + y) % m;
    usize::try_from(r).unwrap()
}

fn reference_sub_mod(x: usize, y: usize, m: usize) -> usize {
    assert!(usize::BITS < i128::BITS);

    let x = x as i128;
    let y = y as i128;
    let m = m as i128;

    let mut r = (x - y) % m;
    if r < 0 {
        r += m;
    }
    usize::try_from(r).unwrap()
}

#[cfg(kani)]
#[kani::proof]
fn check_add_mod() {
    let x = kani::any();
    let y = kani::any();
    let m = kani::any();
    kani::assume(m > 0);
    kani::assume(x <= m);
    kani::assume(y <= m);

    let r = crate::add_mod(x, y, m);
    assert_eq!(r, reference_add_mod(x, y, m));
}

#[cfg(kani)]
#[kani::proof]
fn check_sub_mod() {
    let x = kani::any();
    let y = kani::any();
    let m = kani::any();
    kani::assume(m > 0);
    kani::assume(x <= m);
    kani::assume(y <= m);

    let r = crate::sub_mod(x, y, m);
    assert_eq!(r, reference_sub_mod(x, y, m));
}
