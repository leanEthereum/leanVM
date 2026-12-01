//! Stacking a circuit's registered structure columns into one multilinear polynomial `W`.
//!
//! A recursion circuit's wiring lives in `Structure::registered` columns.
//! Evaluating them directly inside a parent circuit takes work linear in the child's size; stacking every registered
//! column of a fixed circuit into a single power-of-two table `W` lets recursive nodes defer those evaluations via a
//! batching sumcheck and lets the root verifier discharge the single remaining claim `(w_point, W(w_point))` natively.

use std::collections::BTreeMap;

use super::{Circuit, Column};
use crate::field::{E, K, ZERO};
use crate::multilinear::{Placement, eq_kernel, stack_offsets};

/// One registered structure column's position inside a circuit's stacked registered polynomial `W`.
#[derive(Clone, Copy, Debug)]
pub struct RegisteredSlot {
    /// Table index in the circuit.
    pub table: usize,
    /// Column index in `circuit.tables[table]`.
    pub column: usize,
    /// Aligned block placement inside `W`: low `placement.variables == table.log_height` bits index the row, high bits
    /// select this column.
    pub placement: Placement,
}

/// The stacked registered structure polynomial `W` of a circuit.
#[derive(Clone, Debug)]
pub struct RegisteredStack {
    /// Every registered column in canonical `(table, column)` order.
    pub slots: Vec<RegisteredSlot>,
    /// Number of multilinear variables of `W` (`0` when `slots` is empty).
    pub vars: usize,
}

impl RegisteredStack {
    /// Compute the stacking layout for all `Structure::registered` columns of `circuit`.
    pub fn of_circuit(circuit: &Circuit) -> Self {
        let mut refs = Vec::new();
        let mut sizes = Vec::new();
        for (t, table) in circuit.tables.iter().enumerate() {
            for (c, col) in table.columns.iter().enumerate() {
                if let Column::Structure(s) = col
                    && s.registered.is_some()
                {
                    refs.push((t, c));
                    sizes.push(table.log_height);
                }
            }
        }
        if refs.is_empty() {
            return Self {
                slots: Vec::new(),
                vars: 0,
            };
        }
        let (offsets, vars) = stack_offsets(&sizes);
        let slots = refs
            .into_iter()
            .zip(sizes)
            .zip(offsets)
            .map(|(((table, column), variables), index)| RegisteredSlot {
                table,
                column,
                placement: Placement { variables, index },
            })
            .collect();
        Self { slots, vars }
    }

    /// Whether the circuit has no registered structure columns.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Evaluate `W(point)` directly from `circuit`'s registered column values in `O(|W|)` field operations.
    ///
    /// # Panics
    ///
    /// If `point.len() != self.vars` or `circuit` does not match the layout.
    pub fn evaluate(&self, circuit: &Circuit, point: &[E]) -> E {
        assert_eq!(point.len(), self.vars, "registered stack point length");
        if self.slots.is_empty() {
            return ZERO;
        }
        let mut kernels: BTreeMap<usize, Vec<E>> = BTreeMap::new();
        for slot in &self.slots {
            let h = slot.placement.variables;
            kernels.entry(h).or_insert_with(|| eq_kernel(&point[..h]));
        }
        let mut total = ZERO;
        for slot in &self.slots {
            let h = slot.placement.variables;
            let Column::Structure(s) = &circuit.tables[slot.table].columns[slot.column] else {
                unreachable!("slot points to a registered structure column");
            };
            let above = slot.placement.eq_above(point);
            let mle = s.mle_with_kernel(&point[..h], &kernels[&h]);
            total += above * mle;
        }
        total
    }

    /// Fast evaluation `W(0, ..., 0)` at the all-zero point.
    pub fn value_at_zero(&self, circuit: &Circuit) -> E {
        for slot in &self.slots {
            if slot.placement.index == 0 {
                let Column::Structure(s) = &circuit.tables[slot.table].columns[slot.column] else {
                    unreachable!("slot points to a registered structure column");
                };
                let v = s
                    .registered
                    .as_ref()
                    .and_then(|r| r.values().first().copied())
                    .unwrap_or(0);
                return E::from(K(v));
            }
        }
        ZERO
    }

    /// Materialize the flat `2^vars` table of `W` in `K` (little-endian bit order).
    pub fn materialize(&self, circuit: &Circuit) -> Vec<K> {
        let mut out = vec![K(0); 1usize << self.vars];
        for slot in &self.slots {
            let start = slot.placement.index as usize;
            let Column::Structure(s) = &circuit.tables[slot.table].columns[slot.column] else {
                unreachable!("slot points to a registered structure column");
            };
            let vals = s.registered.as_ref().expect("registered column").values();
            for (i, &v) in vals.iter().enumerate() {
                out[start + i] = K(v);
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Channels, KeccakChannels, KeccakSpec, Structure, TableBuilder, keccak_component};
    use crate::multilinear::multilinear_eval;

    #[test]
    fn evaluate_matches_dense_multilinear_eval() {
        let mut ch = Channels::default();
        let pub_c = ch.fresh();
        let kc = KeccakChannels::new(&mut ch);

        let mut t0 = TableBuilder::with_height("t0", 3, 2);
        let c0 = t0.committed("a");
        let _r0 = t0.structure("r0", Structure::registered(vec![11, 22, 33]));
        let _r1 = t0.structure("r1", Structure::registered(vec![0, 1, 99]));
        t0.push("p", vec![crate::circuit::Expr::constant(pub_c), c0]);

        let mut t1 = TableBuilder::with_height("t1", 5, 3);
        let c1 = t1.committed("b");
        let _r2 = t1.structure("r2", Structure::registered(vec![1, 2, 3, 4, 5]));
        t1.pull("q", vec![crate::circuit::Expr::constant(pub_c), c1]);

        let circuit = Circuit {
            name: "reg_stack_test".into(),
            tables: vec![t0.build(), t1.build(), keccak_component(&kc, 1)],
            keccak: KeccakSpec { table: 2, channels: kc },
            public_channel: pub_c,
        };
        circuit.validate().unwrap();

        let stack = RegisteredStack::of_circuit(&circuit);
        assert_eq!(stack.slots.len(), 3);
        let dense = stack.materialize(&circuit);
        let point: Vec<E> = (0..stack.vars)
            .map(|i| E::new(0x1234_5678 + i as u64 * 17, 0x9abc_def0 + i as u64 * 31))
            .collect();
        let expected = multilinear_eval(&dense, &point).unwrap();
        assert_eq!(stack.evaluate(&circuit, &point), expected);
        assert_eq!(
            stack.value_at_zero(&circuit),
            stack.evaluate(&circuit, &vec![ZERO; stack.vars])
        );
    }
}
