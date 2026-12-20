#![forbid(unsafe_code)]

use crate::rational::Rat;
use std::collections::BTreeMap;
use std::ops::{Add, Mul, Neg, Sub};

/// Exact sparse multivariate Laurent polynomial over Q.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Poly {
    pub nvars: usize,
    pub terms: BTreeMap<Vec<i32>, Rat>,
}

impl Poly {
    pub fn zero(nvars: usize) -> Self {
        Self {
            nvars,
            terms: BTreeMap::new(),
        }
    }

    pub fn constant(nvars: usize, c: Rat) -> Self {
        let mut p = Self::zero(nvars);
        if !c.is_zero() {
            p.terms.insert(vec![0; nvars], c);
        }
        p
    }

    pub fn var(nvars: usize, idx: usize) -> Self {
        Self::var_pow(nvars, idx, 1)
    }

    pub fn var_pow(nvars: usize, idx: usize, exp: i32) -> Self {
        let mut p = Self::zero(nvars);
        let mut e = vec![0; nvars];
        e[idx] = exp;
        p.terms.insert(e, Rat::one());
        p
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn add_term(&mut self, exp: Vec<i32>, coeff: Rat) {
        if coeff.is_zero() {
            return;
        }
        let entry = self.terms.entry(exp.clone()).or_insert_with(Rat::zero);
        *entry = entry.clone() + coeff;
        if entry.is_zero() {
            self.terms.remove(&exp);
        }
    }

    pub fn scale(&self, c: &Rat) -> Self {
        if c.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut out = Self::zero(self.nvars);
        for (e, v) in &self.terms {
            out.add_term(e.clone(), v.clone() * c.clone());
        }
        out
    }

    pub fn diff(&self, idx: usize) -> Self {
        let mut out = Self::zero(self.nvars);
        for (e, v) in &self.terms {
            let k = e[idx];
            if k != 0 {
                let mut ne = e.clone();
                ne[idx] = k - 1;
                out.add_term(ne, v.clone() * Rat::from_i64(i64::from(k)));
            }
        }
        out
    }
}

impl Neg for Poly {
    type Output = Self;
    fn neg(self) -> Self {
        let mut out = Self::zero(self.nvars);
        for (e, v) in self.terms {
            out.terms.insert(e, -v);
        }
        out
    }
}

impl Add for Poly {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self {
        assert_eq!(self.nvars, rhs.nvars);
        for (e, v) in rhs.terms {
            self.add_term(e, v);
        }
        self
    }
}

impl Sub for Poly {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for Poly {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        assert_eq!(self.nvars, rhs.nvars);
        let mut out = Self::zero(self.nvars);
        for (e1, v1) in &self.terms {
            for (e2, v2) in &rhs.terms {
                let mut e = Vec::with_capacity(self.nvars);
                for k in 0..self.nvars {
                    e.push(e1[k] + e2[k]);
                }
                out.add_term(e, v1.clone() * v2.clone());
            }
        }
        out
    }
}
