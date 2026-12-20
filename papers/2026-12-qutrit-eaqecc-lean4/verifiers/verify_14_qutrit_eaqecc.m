// Standalone Magma verification script for 14 new pure qutrit EAQECC records
// Field: F_9 = GF(3)[w] / (w^2 + w + 2)
P<x> := PolynomialRing(GF(3));
F<w> := ext<GF(3) | x^2 + x + 2>;

function ConjTranspose(M)
    return Matrix(F, Ncols(M), Nrows(M), [ M[j, i]^3 : i in [1..Ncols(M)], j in [1..Nrows(M)] ]);
end function;

procedure VerifyQutritEAQECC(label, n, r, expected_d, expected_c, rows)
    G_D := Matrix(F, r, n, &cat rows);
    assert Rank(G_D) eq r;
    assert G_D * ConjTranspose(G_D) eq ZeroMatrix(F, r, r);
    D := LinearCode(G_D);
    d := MinimumWeight(D);
    assert d eq expected_d;
    // Compute C = D^{\perp_H} via conjugate of G_D
    G_D_conj := Matrix(F, r, n, [ G_D[i, j]^3 : i in [1..r], j in [1..n] ]);
    H := BasisMatrix(NullspaceOfTranspose(G_D_conj));
    assert Nrows(H) eq n - r;
    assert H * ConjTranspose(G_D) eq ZeroMatrix(F, n - r, r);
    c := Rank(H * ConjTranspose(H));
    assert c eq expected_c;
    k := n - 2*(n - r) + c;
    assert k eq 0;
    printf "PASS %o : [[%o, %o, %o; %o]]_3 (rank(H)=%o, rank(H H^dag)=%o, d(D)=%o)\n", label, n, k, d, c, Nrows(H), c, d;
end procedure;

VerifyQutritEAQECC("[[11,0,9;7]]_3", 11, 2, 9, 7, [
    [w, 0, 2+2*w, 2*w, 2+w, w, 2*w, 2+2*w, 2*w, 2+2*w, 1+2*w],
    [0, 1, 1+w, 1+w, 2*w, 2*w, 2+w, 2*w, 2*w, w, 2*w]
]);

VerifyQutritEAQECC("[[13,0,11;9]]_3", 13, 2, 11, 9, [
    [w, 0, 1+2*w, w, w, 2+2*w, 1+w, 1, 2+w, 2*w, 1+w, w, 2+2*w],
    [0, 1, 1+2*w, 2, 1+2*w, 1+w, 2+2*w, 1, 1, 2+2*w, w, 2+w, 0]
]);

VerifyQutritEAQECC("[[11,0,8;5]]_3", 11, 3, 8, 5, [
    [w, 0, 0, 1, 2+w, w, 2*w, 2+w, 0, 2+w, w],
    [0, w, 0, 1, w, 1+2*w, 2*w, 1+2*w, 1+2*w, 2, 2+w],
    [0, 0, w, 2*w, 2*w, 2+2*w, 2+w, 2, 1, w, w]
]);

VerifyQutritEAQECC("[[12,0,9;6]]_3", 12, 3, 9, 6, [
    [1, 0, 0, 2+2*w, 2*w, 2+2*w, 0, w, w, 2+2*w, 2, 1],
    [0, w, 0, 0, 1+w, 2+2*w, 2*w, 1, 2*w, 1, 2*w, 2+w],
    [0, 0, w, 1+w, 2*w, 2*w, 2*w, 0, 2+2*w, 1+w, 1+w, 2+2*w]
]);

VerifyQutritEAQECC("[[14,0,11;8]]_3", 14, 3, 11, 8, [
    [1, 0, 0, 2+w, 2+w, 2, w, 1+2*w, 1+w, 2*w, w, 1, 2, 0],
    [0, w, 0, 1+w, 2*w, 1, w, 2*w, w, 1, 2*w, w, 2+w, w],
    [0, 0, 1, 2, 1+w, 1+2*w, 2*w, w, 2, 1, 0, 1+w, 2+w, 1+2*w]
]);

VerifyQutritEAQECC("[[18,0,14;12]]_3", 18, 3, 14, 12, [
    [w, 0, 0, w, 2+w, 0, 1, 1, 1+w, 2+2*w, 1+w, 1, 1+2*w, 1, 1+w, 2*w, w, 1+w],
    [0, w, 0, 1, 0, 1+2*w, 2+w, 2, 2+w, 1+2*w, 2, 2+w, 2, 1, 1+2*w, 2+w, 0, 2],
    [0, 0, 1, 2, 1, 2*w, 2, 1+2*w, 1, 2, 2+2*w, w, 0, 2+w, 2, w, 1+w, w]
]);

VerifyQutritEAQECC("[[12,0,8;4]]_3", 12, 4, 8, 4, [
    [2+w, 1+w, 1, w, 2+w, w, 1+2*w, 1+w, 1+2*w, 2+w, 2*w, w],
    [1+2*w, 1+w, w, 2, 2+2*w, 1+w, 1, 1, 2+w, 1+2*w, w, w],
    [1, w, 2+2*w, 1+2*w, 1+w, 2+w, 1+2*w, 1+w, w, 2*w, 1+w, 0],
    [2*w, 2, 2+2*w, 1+2*w, 2*w, 1, w, 1+2*w, 2*w, 1+2*w, 1, 2+2*w]
]);

VerifyQutritEAQECC("[[15,0,10;7]]_3", 15, 4, 10, 7, [
    [2*w, 2*w, 0, w, 1+w, 2+2*w, 2+w, 1+w, 1, 2*w, 1, 2+w, 1+w, 0, 2],
    [2+2*w, 1+2*w, 2+2*w, 2+2*w, 1, 1, 2*w, 1+2*w, 2+2*w, 1+2*w, 1+w, 1+2*w, 1, 1, 1],
    [1+2*w, 2, 1+w, w, 1+2*w, 1, 1, 2, 1, 1+2*w, 2*w, w, w, 1, 2+2*w],
    [2+w, 1+w, 2+w, 1, w, 1+2*w, w, 2*w, 2+2*w, 0, 0, w, 0, 0, w]
]);

VerifyQutritEAQECC("[[16,0,11;8]]_3", 16, 4, 11, 8, [
    [2*w, 2, 2*w, 2*w, 1+2*w, 2, 2+2*w, 2+2*w, 1+2*w, w, 0, 2+2*w, 2+2*w, 1, 1, w],
    [2, 1+w, 1+2*w, w, 0, 0, w, 2+w, 2, w, 2*w, w, 1+w, 1, 1+2*w, 2],
    [2*w, 1+w, w, 2, w, 2, 1+w, 1+w, 2+2*w, 1+w, w, 2+w, 2, 2*w, 1+w, 2],
    [2+2*w, w, 1+w, 1+w, 2+w, 2*w, 1+w, 1+2*w, w, 2+2*w, 2, 2+2*w, 1+2*w, 2, 0, 1]
]);

VerifyQutritEAQECC("[[17,0,12;9]]_3", 17, 4, 12, 9, [
    [w, 0, 0, 0, 1+2*w, 2*w, 2*w, 2+2*w, 2+w, 1+w, 2+2*w, 2+w, 2+2*w, 1, 1, 2+w, 2],
    [0, w, 0, 0, w, 2+2*w, 0, 1+2*w, 1, 1+2*w, 0, w, 2, 2, w, 1+w, 1+2*w],
    [0, 0, w, 0, 2+w, 2+2*w, 1+2*w, 2+w, 1+w, 2+2*w, 2+2*w, 2+2*w, 2+2*w, w, 1+w, 1, 2+2*w],
    [0, 0, 0, 1, 2+w, 1, 1+w, 2, 1+2*w, 2, 2, w, 1+2*w, 1+2*w, w, 1+2*w, 2+2*w]
]);

VerifyQutritEAQECC("[[18,0,13;10]]_3", 18, 4, 13, 10, [
    [w, 0, 0, 0, 2, 1+2*w, 2+2*w, 2+2*w, 1, 2, 1+w, 0, 2+w, 1+2*w, 0, 2*w, 2+w, 2],
    [0, 1, 0, 0, 2+2*w, 1, 0, 2, 1, 1, w, w, 2+2*w, w, 2+w, 2*w, 1, w],
    [0, 0, 1, 0, 2+w, 2, 2*w, 2+2*w, 2+2*w, 1+w, 0, w, 2+2*w, 1+2*w, 1, w, 2+w, 1+2*w],
    [0, 0, 0, w, 2+2*w, 2, 1+w, 2, 2+2*w, 2*w, 2, 1+2*w, 1+2*w, 2*w, 2*w, 2, 1, 0]
]);

VerifyQutritEAQECC("[[19,0,14;11]]_3", 19, 4, 14, 11, [
    [1, 0, 0, 0, 1+2*w, 1, 1, 2*w, w, 1+2*w, 1+w, 1, 2+2*w, 2*w, 1+w, 2, 1, 2*w, 2+2*w],
    [0, 1, 0, 0, 0, 1+w, 2, 2, 1+2*w, 2+w, 2+w, 2+2*w, 2*w, 2*w, w, 0, 2*w, w, 2],
    [0, 0, 1, 0, 2+w, 0, 1+w, 1+w, w, 2+w, 1+w, 2*w, 1+w, 2+w, 1, 1+2*w, 2+w, 1, 2+w],
    [0, 0, 0, w, 1, 2*w, 2, 2*w, 1+w, 2+2*w, 2+w, 1+2*w, 1+w, w, 1+2*w, w, 1+w, 1, 0]
]);

VerifyQutritEAQECC("[[21,0,15;13]]_3", 21, 4, 15, 13, [
    [w, 0, 0, 0, w, 2+w, 2*w, 2*w, 2+w, 2+2*w, 1+w, 2, 1+2*w, 0, w, 2, 1+2*w, 1, 2*w, 1+w, 1+w],
    [0, w, 0, 0, 1, 1, 2, 2*w, w, 1, w, 2+2*w, 2+w, 1, 1+w, 1+2*w, 0, 0, 2+2*w, 2+2*w, 2+w],
    [0, 0, 1, 0, 2, 2*w, 2+w, 2+2*w, 1, 1+w, 2, 2, 2+2*w, 2+w, 1, 0, 2*w, 2*w, 2+2*w, 1+2*w, 1],
    [0, 0, 0, w, 2+w, w, 1, 2+w, w, 2, w, 2+2*w, 2+w, 2, 1+2*w, w, 2+w, 1, w, w, w]
]);

VerifyQutritEAQECC("[[22,0,16;14]]_3", 22, 4, 16, 14, [
    [w, 0, 0, 0, w, 2, 1+w, w, 2*w, 2*w, 2+2*w, 0, 2, 2, w, 1+w, 1+2*w, 0, 1, 1+2*w, 2+w, 2+2*w],
    [0, 1, 0, 0, 2+2*w, w, 1+2*w, 2+w, 1+w, 2, 1+2*w, 1, w, 1+w, 0, 2*w, 2*w, 1+w, 1, 1, 2*w, 1],
    [0, 0, 1, 0, 2*w, 2+w, w, 1, 2*w, w, 2, 2+w, w, 1+2*w, 2+2*w, 1, 1+2*w, 1+2*w, 1, 0, 2+2*w, 0],
    [0, 0, 0, 1, 2, 1+w, 2+w, 2+w, 2+w, 0, 2, 2*w, 2*w, 1+2*w, 1+w, 0, 1+2*w, 2+w, 1+w, 2, 2+2*w, w]
]);

print "ALL 14 QUTRIT EAQECC RECORDS VERIFIED IN MAGMA!";
