//! Only Mapping's compact indices are used here. Preserve the cardinality
//! charges and iteration order of the original fixed-point checker.

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Facts {
    words: Vec<u64>,
    size: usize,
}

impl Facts {
    pub fn empty(count: usize) -> Self {
        Self {
            words: vec![0; count.div_ceil(64)],
            size: 0,
        }
    }

    pub fn full(count: usize) -> Self {
        let mut words = vec![u64::MAX; count.div_ceil(64)];
        if !count.is_multiple_of(64) {
            words[count / 64] = (1 << (count % 64)) - 1;
        }
        Self { words, size: count }
    }

    pub fn len(&self) -> usize {
        self.size
    }

    pub fn contains(&self, id: usize) -> bool {
        self.words[id / 64] & (1 << (id % 64)) != 0
    }

    pub fn insert(&mut self, id: usize) {
        let word = &mut self.words[id / 64];
        let bit = 1 << (id % 64);
        self.size += usize::from(*word & bit == 0);
        *word |= bit;
    }

    pub fn remove(&mut self, id: usize) {
        let word = &mut self.words[id / 64];
        let bit = 1 << (id % 64);
        self.size -= usize::from(*word & bit != 0);
        *word &= !bit;
    }

    pub fn intersect(&mut self, other: &Self) {
        debug_assert_eq!(self.words.len(), other.words.len());
        self.size = 0;
        for (word, mask) in self.words.iter_mut().zip(&other.words) {
            *word &= *mask;
            self.size += word.count_ones() as usize;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn membership_and_work_charges_match_sets_across_word_boundaries() {
        for n in [
            0,
            1,
            63,
            64,
            65,
            127,
            130,
            super::super::MAX_MAPPED_REGISTERS,
        ] {
            let mut expected: BTreeSet<_> = (0..n).collect();
            let mut actual = Facts::full(n);
            for round in 0..8 {
                let mut mask = Facts::empty(n);
                let select = |i: usize| (i + round) % 7 < 5;
                for i in 0..n {
                    if select(i) {
                        mask.insert(i);
                        mask.insert(i);
                    }
                    match (i + round) % 3 {
                        0 => {
                            expected.remove(&i);
                            actual.remove(i);
                            actual.remove(i);
                        }
                        1 => {
                            expected.insert(i);
                            actual.insert(i);
                            actual.insert(i);
                        }
                        _ => {}
                    }
                    assert_eq!(actual.len(), expected.len());
                }
                expected.retain(|&i| select(i));
                actual.intersect(&mask);
                assert_eq!(actual.len(), expected.len());
                assert!((0..n).all(|i| actual.contains(i) == expected.contains(&i)));
            }
        }
    }
}
