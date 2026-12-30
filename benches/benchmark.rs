// Copyright © 2023-2026 Andrea Corbellini and contributors
// SPDX-License-Identifier: BSD-3-Clause

use circular_buffer::CircularBuffer;
use circular_buffer::FixedCircularBuffer;
use criterion::BatchSize;
use criterion::BenchmarkGroup;
use criterion::BenchmarkId;
use criterion::Criterion;
use criterion::Throughput;
use criterion::criterion_group;
use criterion::criterion_main;
use criterion::measurement::Measurement;
use std::ops::Deref;
use std::ops::DerefMut;

#[cfg(feature = "alloc")]
use circular_buffer::HeapCircularBuffer;

fn benchmark_id<B, T>(function_name: &str, buf: &B) -> BenchmarkId
where
    B: Deref<Target = CircularBuffer<T>>,
{
    let capacity = buf.capacity();

    // Convert a fully-qualified type name (`circular_buffer::fixed::FixedCircularBuffer<u32, 10>`
    // to just a plain type name (`FixedCircularBuffer`).
    let type_name = core::any::type_name::<B>();
    let type_name = type_name
        .rsplit_once("::")
        .map(|(_path, type_name)| type_name)
        .unwrap_or(type_name);
    let type_name = type_name
        .split_once("<")
        .map(|(type_name, _params)| type_name)
        .unwrap_or(type_name);

    BenchmarkId::new(
        format!("{type_name}::{function_name}"),
        format!("[{capacity} elements]"),
    )
}

fn bench_push(c: &mut Criterion) {
    fn do_bench<M, B>(group: &mut BenchmarkGroup<'_, M>, buf: &mut B)
    where
        M: Measurement,
        B: DerefMut<Target = CircularBuffer<u32>> + Clone,
    {
        let elements = buf.capacity() as u64;
        group.throughput(Throughput::Elements(elements));

        group.bench_function(benchmark_id("push_back", buf), |b| {
            b.iter(|| {
                buf.push_back(1);
            })
        });

        group.bench_function(benchmark_id("push_front", buf), |b| {
            b.iter(|| {
                buf.push_front(1);
            })
        });
    }

    let mut group = c.benchmark_group("push");

    // FixedCircularBuffer / powers of 10
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 10>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 100>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 1000>::new());

    // FixedCircularBuffer / powers of 2
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 16>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 128>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 1024>::new());

    // FixedCircularBuffer / primes
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 11>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 101>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 1009>::new());

    #[cfg(feature = "alloc")]
    {
        // HeapCircularBuffer / powers of 10
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(10),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(100),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(1000),
        );

        // HeapCircularBuffer / powers of 2
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(16),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(128),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(1024),
        );

        // HeapCircularBuffer / primes
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(11),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(101),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(1009),
        );
    }

    group.finish();
}

fn bench_pop(c: &mut Criterion) {
    fn do_bench<M, B>(group: &mut BenchmarkGroup<'_, M>, buf: &mut B)
    where
        M: Measurement,
        B: DerefMut<Target = CircularBuffer<u32>> + Clone,
    {
        buf.fill(0);

        let elements = buf.capacity() as u64;
        group.throughput(Throughput::Elements(elements));

        group.bench_function(benchmark_id("pop_back", buf), |b| {
            b.iter_batched_ref(
                || buf.clone(),
                |buf| {
                    assert_eq!(buf.len(), buf.capacity());
                    for _ in 0..buf.capacity() {
                        buf.pop_back();
                    }
                },
                BatchSize::SmallInput,
            )
        });

        group.bench_function(benchmark_id("pop_front", buf), |b| {
            b.iter_batched_ref(
                || buf.clone(),
                |buf| {
                    assert_eq!(buf.len(), buf.capacity());
                    for _ in 0..buf.capacity() {
                        buf.pop_front();
                    }
                },
                BatchSize::SmallInput,
            )
        });
    }

    let mut group = c.benchmark_group("pop");

    // FixedCircularBuffer / powers of 10
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 10>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 100>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 1000>::new());

    // FixedCircularBuffer / powers of 2
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 16>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 128>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 1024>::new());

    // FixedCircularBuffer / primes
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 11>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 101>::new());
    do_bench(&mut group, &mut FixedCircularBuffer::<u32, 1009>::new());

    #[cfg(feature = "alloc")]
    {
        // HeapCircularBuffer / powers of 10
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(10),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(100),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(1000),
        );

        // HeapCircularBuffer / powers of 2
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(16),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(128),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(1024),
        );

        // HeapCircularBuffer / primes
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(11),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(101),
        );
        do_bench(
            &mut group,
            &mut HeapCircularBuffer::<u32>::with_capacity(1009),
        );
    }

    group.finish();
}

criterion_group!(benches, bench_push, bench_pop);
criterion_main!(benches);
