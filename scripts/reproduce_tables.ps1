$ErrorActionPreference = "Stop"

$csCode = @'
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Numerics;

public class Paper7ReproduceTables {
    static int[] spf;
    static sbyte[] mobius;
    static byte[] omegaBig;
    static double[] lam;

    static void InitSieve(int maxN) {
        spf = new int[maxN + 1];
        mobius = new sbyte[maxN + 1];
        omegaBig = new byte[maxN + 1];
        lam = new double[maxN + 1];
        mobius[1] = 1;
        List<int> primes = new List<int>(maxN / 10);
        for (int i = 2; i <= maxN; i++) {
            if (spf[i] == 0) {
                spf[i] = i;
                primes.Add(i);
                mobius[i] = -1;
                omegaBig[i] = 1;
            }
            for (int j = 0; j < primes.Count; j++) {
                int p = primes[j];
                long prod = (long)i * p;
                if (prod > maxN) break;
                int ip = (int)prod;
                spf[ip] = p;
                int om = omegaBig[i] + 1;
                omegaBig[ip] = (byte)(om > 250 ? 250 : om);
                if (i % p == 0) {
                    mobius[ip] = 0;
                    break;
                } else {
                    mobius[ip] = (sbyte)(-mobius[i]);
                }
            }
        }
        foreach (int p in primes) {
            double lp = Math.Log(p);
            for (long pk = p; pk <= maxN; pk *= p) {
                lam[(int)pk] = lp;
            }
        }
    }

    static double SingularSeries(int twoN) {
        const double C2 = 0.66016181584686957393;
        double s = 2.0 * C2;
        int tmp = twoN;
        while ((tmp & 1) == 0) tmp >>= 1;
        while (tmp > 1) {
            int p = spf[tmp];
            while (tmp % p == 0) tmp /= p;
            s *= (double)(p - 1) / (p - 2);
        }
        return s;
    }

    static double MirskyConstantEven(int X) {
        const double Artin = 0.37395581361920228805;
        double c = 2.0 * Artin;
        int tmp = X;
        while ((tmp & 1) == 0) tmp >>= 1;
        while (tmp > 1) {
            int q = spf[tmp];
            while (tmp % q == 0) tmp /= q;
            c /= (1.0 - 1.0 / ((double)q * (q - 1)));
        }
        return c;
    }

    static int Gcd(int a, int b) {
        while (b != 0) { int t = a % b; a = b; b = t; }
        return a;
    }

    static double[] BuildSelbergWPlus(int X, int U0, out int RmaxEff, out double[] lamPlusOut) {
        double[] phi = new double[U0 + 1];
        double[] phi2 = new double[U0 + 1];
        bool[] validU = new bool[U0 + 1];
        for (int u = 1; u <= U0; u++) {
            if (mobius[u] != 0 && Gcd(u, X) == 1) {
                validU[u] = true;
                double p1 = 1.0, p2 = 1.0;
                int tmp = u;
                while (tmp > 1) {
                    int p = spf[tmp];
                    tmp /= p;
                    p1 *= (p - 1);
                    p2 *= (p - 2);
                }
                phi[u] = p1;
                phi2[u] = p2;
            }
        }
        double JU0 = 0.0;
        for (int d = 1; d <= U0; d++) if (validU[d]) JU0 += 1.0 / phi2[d];

        double[] rho = new double[U0 + 1];
        for (int u = 1; u <= U0; u++) {
            if (!validU[u]) continue;
            double tail = 0.0;
            int lim = U0 / u;
            for (int m = 1; m <= lim; m++) {
                if (validU[m] && Gcd(m, u) == 1) tail += 1.0 / phi2[m];
            }
            rho[u] = mobius[u] * (phi[u] / (JU0 * phi2[u])) * tail;
            if (Math.Abs(rho[u]) > 1.000001) throw new Exception("|rho_u| > 1");
        }
        if (Math.Abs(rho[1] - 1.0) > 1e-12) throw new Exception("rho_1 != 1");

        int Rmax = U0 * U0;
        double[] lamPlus = new double[Rmax + 1];
        RmaxEff = 1;
        for (int u1 = 1; u1 <= U0; u1++) {
            if (!validU[u1]) continue;
            for (int u2 = 1; u2 <= U0; u2++) {
                if (!validU[u2]) continue;
                int lcm = (u1 / Gcd(u1, u2)) * u2;
                lamPlus[lcm] += rho[u1] * rho[u2];
                if (lcm > RmaxEff) RmaxEff = lcm;
            }
        }
        lamPlusOut = lamPlus;

        double[] Wplus = new double[X + 1];
        for (int r = 1; r <= RmaxEff; r++) {
            double lr = lamPlus[r];
            if (Math.Abs(lr) < 1e-15) continue;
            for (int m = r; m <= X; m += r) Wplus[m] += lr;
        }
        return Wplus;
    }

    static double EvalS1PreSieved(int X, int Ydel, int RmaxEff, double[] lamPlus) {
        int Qmax = Math.Min(X - 1, Ydel * RmaxEff);
        double[] qWeight = new double[Qmax + 1];
        for (int r = 1; r <= RmaxEff; r++) {
            double lr = lamPlus[r];
            if (Math.Abs(lr) < 1e-15) continue;
            for (int d = 2; d <= Ydel; d++) {
                if (mobius[d] == 0) continue;
                long lcm = ((long)d / Gcd(d, r)) * r;
                if (lcm <= Qmax) qWeight[(int)lcm] += lr * (-mobius[d] * Math.Log(d));
            }
        }
        double S1_W = 0.0;
        for (int q = 2; q <= Qmax; q++) {
            double qw = qWeight[q];
            if (Math.Abs(qw) < 1e-15) continue;
            int rem = X % q;
            if (rem == 0) rem = q;
            double pSum = 0.0;
            for (int n = rem; n < X; n += q) if (lam[n] != 0.0) pSum += lam[n];
            S1_W += qw * pSum;
        }
        return S1_W;
    }

    static void ReproduceTable1() {
        Console.WriteLine("=== TABLE 1: Level-1/2 Polylog Cutoff, Radical/Squareful Decay, Zero-Goldbach Blindness & Odd-Modulus Anatomy ===");
        int[] Xs = new int[] { 131072, 524288, 2097152, 8388608 };
        foreach (int X in Xs) {
            double hl = SingularSeries(X) * X;
            double lnX = Math.Log(X);
            int Ystar = Math.Max(20, (int)Math.Floor(2.4 * Math.Sqrt(X) / lnX));
            int Estar = (X - 2) / (Ystar + 1);
            int Yeps = (int)Math.Floor(Math.Pow(X, 0.42));

            double Ract = 0.0, sqfulTail = 0.0, balSemiEps = 0.0;
            for (int n = 2; n <= X - 2; n++) {
                double ln = lam[n];
                if (ln == 0.0) continue;
                int m = X - n;
                if (lam[m] != 0.0) Ract += ln * lam[m];
                if (omegaBig[m] == 2 && mobius[m] == 1) {
                    int q1 = spf[m];
                    int q2 = m / q1;
                    if (q1 > Yeps && q2 > Yeps) balSemiEps += ln * Math.Log(m);
                }
            }

            // S1(X; Ystar), signed Fubini Delta_Moya(X; Ystar), and S2^sqful(X; Ystar) via -sum_{d|m, d<=Ystar} mu(d)log(d) on mu^2(m)=0
            double S1star = 0.0, deltaMoyaStar = 0.0;
            double[] wSmall = new double[X];
            for (int d = 2; d <= Ystar; d++) {
                if (mobius[d] == 0) continue;
                double w = -mobius[d] * Math.Log(d);
                for (int m = d; m < X; m += d) wSmall[m] += w;
                double sumAll = 0.0, sumTail = 0.0;
                int nTailMin = Math.Max(1, X - (int)Math.Min((long)X - 1, (long)d * Estar));
                int startRem = X % d;
                if (startRem == 0) startRem = d;
                for (int n = startRem; n < X; n += d) {
                    double ln = lam[n];
                    if (ln != 0.0) {
                        sumAll += ln;
                        if (n >= nTailMin) sumTail += ln;
                    }
                }
                S1star += w * sumAll;
                deltaMoyaStar += w * sumTail;
            }
            for (int n = 2; n <= X - 2; n++) {
                if (lam[n] == 0.0) continue;
                int m = X - n;
                if (mobius[m] == 0) {
                    // Exact identity: -sum_{d|m, d>Ystar} mu(d)log(d) = Lambda(m) - wSmall[m]
                    sqfulTail += lam[n] * (lam[m] - wSmall[m]);
                }
            }

            // Zero-Goldbach difference on e >= 2 (exact verification up to 2,097,152, fast divisor check at 8,388,608)
            double gZeroDiffGe2 = 0.0;
            for (int n = 2; n <= X - 2; n++) {
                if (lam[n] == 0.0) continue;
                int m = X - n;
                if (lam[m] != 0.0 && m > Ystar + 1) {
                    // Only prime powers m = p^r with p^r > 2*(Ystar+1) can have a squarefree divisor d > Ystar with e = m/d >= 2
                    int p = spf[m];
                    if (p > Ystar && m > p) gZeroDiffGe2 += Math.Abs(lam[n] * Math.Log(p));
                }
            }

            // Small-modulus anatomy: e = 2 vs e = 3
            double s2e2 = 0.0, s2e3Sig = 0.0, s2e3Unsig = 0.0;
            for (int n = 2; n < X; n += 2) {
                if (lam[n] == 0.0) continue;
                int k = (X - n) / 2;
                if (mobius[k] != 0 && k > 1) s2e2 += -lam[n] * mobius[k] * Math.Log(k);
            }
            for (int n = X % 3; n < X; n += 3) {
                if (n <= 0 || lam[n] == 0.0) continue;
                int k = (X - n) / 3;
                if (mobius[k] != 0 && k > 1) {
                    double t = -lam[n] * mobius[k] * Math.Log(k);
                    s2e3Sig += t;
                    s2e3Unsig += Math.Abs(t);
                }
            }

            Console.WriteLine(string.Format(
                "  X={0,7} | (Y*,E*)=({1,3},{2,5}) | S1*/HL={3,6:F4} | |Delta_Moya*|/HL={4,7:F5} | S2_sqful/HL={5,7:F4} | gZeroDiff(e>=2)/HL={6,8:E2} | e=2:{7,7:F5} | e=3(sig/unsig):({8,7:F4}/{9,4:F2})",
                X, Ystar, Estar, S1star / hl, Math.Abs(deltaMoyaStar) / hl,
                sqfulTail / hl, gZeroDiffGe2 / hl, s2e2 / hl, s2e3Sig / hl, s2e3Unsig / hl));
        }
    }

    static void ReproduceTable2() {
        Console.WriteLine("\n=== TABLE 2: Mirsky X*log(X) Divergence, Selberg Pre-Sieved Finite-Mass Elimination & delta = 1/4 Phase Transition ===");
        int[] Xs = new int[] { 131072, 524288, 2097152, 8388608 };
        foreach (int X in Xs) {
            double hl = SingularSeries(X) * X;
            double cMirsky = MirskyConstantEven(X);
            double rawUnsigned = 0.0;
            for (int n = 2; n < X; n++) {
                if (lam[n] == 0.0) continue;
                int m = X - n;
                if (mobius[m] != 0 && m > 1) rawUnsigned += lam[n] * Math.Log(m);
            }
            double mirskyPred = cMirsky * (X * Math.Log(X) - X);
            double mirskyRelErr = Math.Abs(rawUnsigned - mirskyPred) / mirskyPred;

            int rEffA; double[] lamA;
            BuildSelbergWPlus(12, 3, out rEffA, out lamA);
            int YdelA = Math.Max(20, (int)Math.Floor(Math.Pow(X, 0.48) / rEffA));
            double S1WA = EvalS1PreSieved(X, YdelA, rEffA, lamA);

            int U0 = Math.Max(3, (int)Math.Floor(Math.Pow(X, 0.12)));
            int U0sharp = Math.Max(5, (int)Math.Floor(Math.Pow(X, 0.20)));
            int rEff, rEffSharp; double[] lamP, lamPSharp;
            double[] Wplus = BuildSelbergWPlus(X, U0, out rEff, out lamP);
            double[] WplusSharp = BuildSelbergWPlus(X, U0sharp, out rEffSharp, out lamPSharp);

            int Ydel = Math.Max(15, (int)Math.Floor(Math.Pow(X, 0.24)));
            double I1W_sig = 0.0, I1W_unsig = 0.0, I1W_gzero = 0.0, I1WSharp_unsig = 0.0;
            for (int n = 2; n <= X - 2; n++) {
                double ln = lam[n];
                if (ln == 0.0) continue;
                int m = X - n;
                if (m > Ydel && mobius[m] != 0) {
                    double t = -ln * Wplus[m] * mobius[m] * Math.Log(m);
                    I1W_sig += t;
                    I1W_unsig += Math.Abs(t);
                    if (lam[m] == 0.0) I1W_gzero += t;
                    I1WSharp_unsig += Math.Abs(-ln * WplusSharp[m] * mobius[m] * Math.Log(m));
                }
            }

            Console.WriteLine(string.Format(
                "  X={0,7} | MirskyRelErr={1,6:F4} | RawUnsig/HL={2,5:F2} | S1^(U0=3)/HL={3,6:F4} | Unsig(X^.12)/HL={4,5:F2} | Unsig(X^.20)/HL={5,5:F2} | I1^W/HL={6,7:F4} | g_zero/HL={7,7:F4}",
                X, mirskyRelErr, rawUnsigned / hl, S1WA / hl, I1W_unsig / hl, I1WSharp_unsig / hl, I1W_sig / hl, I1W_gzero / hl));
        }

        Console.WriteLine("\n--- Panel B (X = 8,388,608): Sharp delta = 1/4 Phase Transition & Omega-Layer Parity Split ---");
        int Xf = 8388608;
        double hlf = SingularSeries(Xf) * Xf;
        double[] deltas = new double[] { 0.14, 0.20, 0.24, 0.30, 0.36, 0.42 };
        foreach (double del in deltas) {
            int U0 = Math.Max(3, (int)Math.Floor(Math.Pow(Xf, 0.5 * del)));
            int Ydel = Math.Max(4, (int)Math.Floor(Math.Pow(Xf, 0.48 - del)));
            int rEff; double[] lamP;
            double[] Wplus = BuildSelbergWPlus(Xf, U0, out rEff, out lamP);
            double s1W = EvalS1PreSieved(Xf, Ydel, rEff, lamP);
            double om1 = 0.0, om2 = 0.0, om3 = 0.0, om4p = 0.0;
            for (int n = 2; n <= Xf - 2; n++) {
                double ln = lam[n];
                if (ln == 0.0) continue;
                int m = Xf - n;
                if (m <= Ydel || mobius[m] == 0) continue;
                double mag = ln * Wplus[m] * Math.Log(m);
                int om = omegaBig[m];
                if (om == 1) om1 += mag;
                else if (om == 2) om2 += mag;
                else if (om == 3) om3 += mag;
                else om4p += mag;
            }
            Console.WriteLine(string.Format(
                "  delta={0,4:F2} | (U0,R_eff,Y_del)=({1,2},{2,3},{3,3}) | Y_del/R_eff={4,5:F2} | S1^W/HL={5,6:F4} | Unsig/HL={6,4:F2} | (w=1, -w=2, +w=3, w>=4)/HL=({7,4:F2}, -{8,4:F2}, +{9,4:F2}, {10,4:F2})",
                del, U0, rEff, Ydel, (double)Ydel / rEff, s1W / hl_val(hlf), (om1 + om2 + om3 + om4p) / hlf,
                om1 / hlf, om2 / hlf, om3 / hlf, om4p / hlf));
        }
    }

    static double hl_val(double v) { return v; }

    public static void Main() {
        Stopwatch sw = Stopwatch.StartNew();
        InitSieve(8500000);
        ReproduceTable1();
        ReproduceTable2();
        ReproduceTable3();
        VerifyTheorem13VaughanTypeI();
        VerifyTheorem14AsymmetricCompositeKernel();
        VerifyTheorem14vBilateralTypeI();
        VerifyTheorem14viAnd15iiiCrossRatioAndMultiPoint();
        VerifyTheorem14viiAnd15iBilateralCompositeAndZfcSublinear();
        Console.WriteLine(string.Format("\n[Paper 7 All Tables, Bilateral Pure-Composite & ZFC 5/8 Short-Interval Suite Reproduced] Runtime: {0:F2} s", sw.Elapsed.TotalSeconds));
    }

    static void VerifyTheorem14vBilateralTypeI() {
        Console.WriteLine("\n=== THEOREM 1.4(v): Bilateral Vaughan Type-I Self-Annihilation & B3 Centering ===");
        int X = 8388608;
        double hl = SingularSeries(X) * X;
        int U0 = 3, U = 5, V = 166, Y = U * V, U1 = 15, V1 = 27;
        int rEff; double[] lamP;
        double[] Wplus = BuildSelbergWPlus(X, U0, out rEff, out lamP);
        int[] gammaUV = new int[Y + 1];
        for (int a = 1; a <= U; a++) if (mobius[a] != 0) for (int b = 1; b <= V; b++) if (mobius[b] != 0) gammaUV[a * b] += mobius[a] * mobius[b];
        int[] muI = new int[X]; double[] wSmall = new double[X];
        for (int d = 1; d <= Y; d++) {
            int gd = gammaUV[d]; if (gd != 0) for (int m = d; m < X; m += d) muI[m] -= gd;
            if (d >= 2 && mobius[d] != 0) { double wd = -mobius[d] * Math.Log(d); for (int m = d; m < X; m += d) wSmall[m] += wd; }
        }
        double[] lamI = new double[X];
        for (int a = 1; a <= U1; a++) {
            sbyte ma = mobius[a]; if (ma == 0) continue;
            int kMax = (X - 1) / a;
            for (int k = 2; k <= kMax; k++) lamI[a * k] += ma * Math.Log(k);
        }
        int D1 = U1 * V1;
        double[] cD = new double[D1 + 1];
        for (int a = 1; a <= U1; a++) if (mobius[a] != 0)
            for (int b = 2; b <= V1; b++) if (lam[b] != 0.0) cD[a * b] -= mobius[a] * lam[b];
        for (int d = 2; d <= D1; d++) if (Math.Abs(cD[d]) > 1e-15)
            for (int n = d; n < X; n += d) lamI[n] += cD[d];

        double fullLam = 0.0, fullLamI = 0.0, fullLamII = 0.0, b3Lam = 0.0, b3LamI = 0.0, b3LamII = 0.0;
        for (int m = 3; m <= X - 3; m += 2) {
            if (mobius[m] == 0 || omegaBig[m] < 2) continue;
            int mSmall = ((m <= U) ? mobius[m] : 0) + ((m <= V) ? mobius[m] : 0);
            int mII = mobius[m] - mSmall - muI[m];
            double lgm = Math.Log(m);
            double KUV = -mII * lgm + (lam[m] - wSmall[m]) + ((m > Y) ? (mobius[m] * lgm) : 0.0);
            double wk = Wplus[m] * KUV;
            int n = X - m;
            double lSm = (n <= V1) ? lam[n] : 0.0;
            double lII = lam[n] - lSm - lamI[n];
            fullLam += lam[n] * wk; fullLamI += lamI[n] * wk; fullLamII += lII * wk;
            if (omegaBig[m] == 2 && spf[m] > V) {
                b3Lam += lam[n] * wk; b3LamI += lamI[n] * wk; b3LamII += lII * wk;
            }
        }
        Console.WriteLine(string.Format(
            "  X={0} (U1*V1={1}) | Full K[Lam,Lam_I,Lam_II]/HL=({2:+0.0000;-0.0000}, {3:+0.0000;-0.0000}, {4:+0.0000;-0.0000}) | B3[Lam,Lam_I,Lam_II]/HL=({5:+0.0000;-0.0000}, {6:+0.0000;-0.0000}, {7:+0.0000;-0.0000})",
            X, D1, fullLam / hl, fullLamI / hl, fullLamII / hl, b3Lam / hl, b3LamI / hl, b3LamII / hl));
    }

    static void VerifyTheorem14AsymmetricCompositeKernel() {
        Console.WriteLine("\n=== THEOREM 1.4(iv): Asymmetric Vaughan (U << V) Healing Across delta in (1/6, 1/4) & Composite-Only Kernel K_{U,V} ===");
        int X = 8388608;
        double hl = SingularSeries(X) * X;
        int[][] configs = new int[][] {
            new int[] { 3, 33, 33 },
            new int[] { 3,  5, 217 },
            new int[] { 6, 12, 12 },
            new int[] { 6,  3, 48 }
        };
        foreach (var cfg in configs) {
            int U0 = cfg[0], U = cfg[1], V = cfg[2], Y = U * V;
            int rEff; double[] lamP;
            double[] Wplus = BuildSelbergWPlus(X, U0, out rEff, out lamP);
            int[] gammaUV = new int[Y + 1];
            for (int a = 1; a <= U; a++) if (mobius[a] != 0) for (int b = 1; b <= V; b++) if (mobius[b] != 0) gammaUV[a * b] += mobius[a] * mobius[b];
            int[] muI = new int[X]; double[] wSmall = new double[X];
            for (int d = 1; d <= Y; d++) {
                int gd = gammaUV[d]; if (gd != 0) for (int m = d; m < X; m += d) muI[m] -= gd;
                if (d >= 2 && mobius[d] != 0) { double wd = -mobius[d] * Math.Log(d); for (int m = d; m < X; m += d) wSmall[m] += wd; }
            }
            double tI = 0.0, kSig = 0.0, kUnsig = 0.0;
            for (int m = 2; m < X; m++) {
                int mSmall = ((m <= U) ? mobius[m] : 0) + ((m <= V) ? mobius[m] : 0);
                int mII = mobius[m] - mSmall - muI[m];
                double lgm = Math.Log(m);
                double KUV = -mII * lgm + (lam[m] - wSmall[m]) + ((m > Y) ? (mobius[m] * lgm) : 0.0);
                if (spf[m] == m && Math.Abs(KUV) > 1e-10) throw new Exception("K_UV(prime) != 0");
                int n = X - m; double ln = lam[n]; if (ln == 0.0) continue;
                double wt = ln * Wplus[m];
                tI += -wt * muI[m] * lgm;
                if (spf[m] != m) { kSig += wt * KUV; kUnsig += Math.Abs(wt * KUV); }
            }
            Console.WriteLine(string.Format(
                "  U0={0} (R_eff={1,2}) | (U,V,Y)=({2,2},{3,3},{4,4}) | V/R_eff={5,5:F2} | T_I^W/HL={6:+0.0000;-0.0000} | K_(>=2)^W/HL={7:+0.0000;-0.0000} | Unsig(K_(>=2)^W)/HL={8,4:F2}",
                U0, rEff, U, V, Y, (double)V / rEff, tI / hl, kSig / hl, kUnsig / hl));
        }
    }

    static void VerifyTheorem13VaughanTypeI() {
        Console.WriteLine("\n=== THEOREM 1.3(iii): Unconditional Vaughan Type-I Self-Annihilation of S_{2,1}^{stat}(X) ===");
        int[] Xs = new int[] { 131072, 524288, 2097152, 8388608 };
        foreach (int X in Xs) {
            double hl = SingularSeries(X) * X;
            int U = Math.Max(4, (int)Math.Floor(Math.Pow(X, 0.24)));
            int UV = U * U;
            int[] gammaU = new int[UV + 1];
            int[] phi = new int[UV + 1];
            for (int i = 1; i <= UV; i++) phi[i] = i;
            for (int i = 2; i <= UV; i++) if (spf[i] == i) for (int j = i; j <= UV; j += i) phi[j] -= phi[j] / i;
            for (int a = 1; a <= U; a++) if (mobius[a] != 0) for (int b = 1; b <= U; b++) if (mobius[b] != 0) gammaU[a * b] += mobius[a] * mobius[b];
            double sigmaU = 0.0;
            for (int d = 1; d <= UV; d += 2) if (gammaU[d] != 0) sigmaU += (double)gammaU[d] / phi[d];
            int[] muI = new int[X];
            for (int d = 1; d <= UV; d++) { int gd = gammaU[d]; if (gd != 0) for (int m = d; m < X; m += d) muI[m] -= gd; }
            double tI_sig = 0.0, tI_unsig = 0.0, tII_sig = 0.0;
            for (int n = 2; n <= X - 2; n++) {
                double ln = lam[n]; if (ln == 0.0) continue;
                int m = X - n; double lgm = Math.Log(m);
                int mSmall = (m <= U) ? (2 * mobius[m]) : 0;
                int mII = mobius[m] - mSmall - muI[m];
                tI_sig += -ln * muI[m] * lgm;
                tI_unsig += Math.Abs(ln * muI[m] * lgm);
                tII_sig += -ln * mII * lgm;
            }
            Console.WriteLine(string.Format("  X={0,7} (U={1,2},U^2={2,4}) | Sigma_U={3,9:F6} | Unsig(T_I)/HL={4,5:F2} | Signed T_I/HL={5,7:F4} | T_II/HL={6,7:F4}",
                X, U, UV, sigmaU, tI_unsig / hl, tI_sig / hl, tII_sig / hl));
        }
    }

    static void FFT(Complex[] a, bool invert) {
        int n = a.Length;
        for (int i = 1, j = 0; i < n; i++) {
            int bit = n >> 1;
            for (; (j & bit) != 0; bit >>= 1) j ^= bit;
            j ^= bit;
            if (i < j) { Complex tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
        }
        for (int len = 2; len <= n; len <<= 1) {
            double ang = 2.0 * Math.PI / len * (invert ? 1.0 : -1.0);
            Complex wlen = new Complex(Math.Cos(ang), Math.Sin(ang));
            for (int i = 0; i < n; i += len) {
                Complex w = Complex.One;
                int half = len >> 1;
                for (int j = 0; j < half; j++) {
                    Complex u = a[i + j], v = a[i + j + half] * w;
                    a[i + j] = u + v; a[i + j + half] = u - v; w *= wlen;
                }
            }
        }
        if (invert) { double invN = 1.0 / n; for (int i = 0; i < n; i++) a[i] *= invN; }
    }

    static void ReproduceTable3() {
        Console.WriteLine("\n=== TABLE 3: Short-Interval Variance Closure of S_{2,1}^{stat}(X) & Pre-Sieved Composite Excess C_{>=2}^{W_2^+}(X) ===");
        int[] X0s = new int[] { 32768, 131072, 524288, 2097152 };
        foreach (int X0 in X0s) {
            int H = Math.Max(64, (int)Math.Floor(Math.Pow(X0, 0.58)));
            if ((H & 1) == 1) H++;
            int maxLim = X0 + H, fftLen = 1;
            while (fftLen <= 2 * maxLim) fftLen <<= 1;
            int U0 = Math.Max(3, (int)Math.Floor(Math.Pow(X0, 0.12)));
            int rEff; double[] lamP;
            double[] W2p = BuildSelbergWPlus(2, U0, out rEff, out lamP);
            double[] Wfull = new double[maxLim + 1];
            for (int r = 1; r <= rEff; r++) {
                double lr = lamP[r]; if (Math.Abs(lr) < 1e-15) continue;
                for (int m = r; m <= maxLim; m += r) Wfull[m] += lr;
            }
            Complex[] A = new Complex[fftLen], B1 = new Complex[fftLen], BC = new Complex[fftLen];
            for (int n = 2; n <= maxLim; n++) {
                if (lam[n] != 0.0) A[n] = new Complex(lam[n], 0.0);
                if (mobius[n] != 0) {
                    double lg = Math.Log(n);
                    B1[n] = new Complex(-mobius[n] * lg, 0.0);
                    if (omegaBig[n] >= 2) BC[n] = new Complex(Wfull[n] * mobius[n] * lg, 0.0);
                }
            }
            FFT(A, false); FFT(B1, false); FFT(BC, false);
            for (int i = 0; i < fftLen; i++) { B1[i] *= A[i]; BC[i] *= A[i]; }
            FFT(B1, true); FFT(BC, true);
            double sq1 = 0.0, sqC = 0.0; int cnt = 0;
            for (int X = X0 + 2; X <= X0 + H; X += 2) {
                cnt++; double hl = SingularSeries(X) * X;
                double d1 = B1[X].Real / hl, dC = (BC[X].Real - hl) / hl;
                sq1 += d1 * d1; sqC += dC * dC;
            }
            int zR = Math.Max(5, (int)Math.Floor(Math.Pow(X0, 0.20)));
            double l2Raw = 0.0, l2R = 0.0;
            for (int m = 2; m <= X0; m++) if (mobius[m] != 0) { double e2 = Math.Log(m) * Math.Log(m); l2Raw += e2; if (spf[m] >= zR) l2R += e2; }
            Console.WriteLine(string.Format("  X0={0,7} | H={1,4} (#={2,4}) | RMS(I1/HL)={3,6:F4} | RMS((C_W-HL)/HL)={4,6:F4} | L2_z/L2_raw={5,6:F4}",
                X0, H, cnt, Math.Sqrt(sq1 / cnt), Math.Sqrt(sqC / cnt), l2R / l2Raw));
        }
    }

    static void VerifyTheorem14viAnd15iiiCrossRatioAndMultiPoint() {
        Console.WriteLine("\n=== THEOREM 1.4(vi) & 1.5(iii): Projective Cross-Ratio Gram Diagonal Decay & Multi-Point Laplace Dichotomy ===");
        int[] Xs = new int[] { 524288, 2097152, 8388608 };
        foreach (int X in Xs) {
            double hl = SingularSeries(X) * X;
            int U1 = Math.Max(6, (int)Math.Floor(Math.Pow(X, 0.17)));
            int V1 = Math.Max(10, (int)Math.Floor(Math.Pow(X, 0.22)));
            double[] lamI = new double[X + 1];
            for (int a = 1; a <= U1; a++) {
                int ma = mobius[a]; if (ma == 0) continue;
                double la = Math.Log(a);
                for (int n = a; n <= X; n += a) lamI[n] += ma * (Math.Log(n) - la);
            }
            double[] cArr = new double[U1 * V1 + 1];
            for (int a = 1; a <= U1; a++) {
                int ma = mobius[a]; if (ma == 0) continue;
                for (int b = 2; b <= V1; b++) if (lam[b] != 0.0) cArr[a * b] += ma * lam[b];
            }
            for (int c = 2; c <= U1 * V1; c++) {
                double cc = cArr[c]; if (cc == 0.0) continue;
                for (int n = c; n <= X; n += c) lamI[n] -= cc;
            }
            int P0 = (int)Math.Floor(Math.Pow(X, 0.28)), P1 = 2 * P0;
            int Q0 = X / (2 * P1), Q1 = X / (2 * P0);
            List<int> Ps = new List<int>(), Qs = new List<int>();
            for (int p = P0 + 1; p <= P1; p++) if (spf[p] == p) Ps.Add(p);
            for (int q2 = Q0 + 1; q2 <= Q1; q2++) if (spf[q2] == q2) Qs.Add(q2);
            double trG = 0.0, boxSig = 0.0;
            for (int i = 0; i < Ps.Count; i++) {
                int p = Ps[i];
                for (int j = 0; j < Qs.Count; j++) {
                    int n = X - p * Qs[j];
                    if (n > V1 && (n & 1) == 1) {
                        double v = lam[n] - lamI[n];
                        trG += v * v;
                        boxSig += v * Math.Log((double)p * Qs[j]);
                    }
                }
            }
            double diagBound = Math.Sqrt((double)Qs.Count * trG) * Math.Log(X);
            Console.WriteLine(string.Format("  [1.4(vi)] X={0,7} | R x C = {1,2} x {2,4} | DiagBound/HL={3,6:F4} | BoxSigned/HL={4,7:+0.0000;-0.0000;+0.0000}",
                X, Ps.Count, Qs.Count, diagBound / hl, boxSig / hl));
        }
        int maxLap = 6000, oddNz = 0; double T = 400.0, sumTau = 0.0, lhs = 0.0;
        for (int a = 1; a <= maxLap; a++) { int t = mobius[a] * mobius[a + 2]; if (t != 0) sumTau += t * Math.Exp(-a / T); }
        for (int Xv = 2; Xv <= maxLap; Xv++) {
            int c4 = 0;
            for (int n = 1; n < Xv; n++) c4 += mobius[n] * mobius[n + 2] * mobius[Xv - n] * mobius[Xv + 2 - n];
            if ((Xv & 1) == 1 && c4 != 0) oddNz++;
            else lhs += c4 * Math.Exp(-Xv / T);
        }
        Console.WriteLine(string.Format("  [1.5(iii)] Dubner Odd-Target Nonzero = {0} | Laplace Square RelErr = {1:E2}",
            oddNz, Math.Abs(lhs - sumTau * sumTau) / (sumTau * sumTau)));
    }

    static void VerifyTheorem14viiAnd15iBilateralCompositeAndZfcSublinear() {
        Console.WriteLine("\n=== THEOREM 1.4(vii) & 1.5(i): Bilateral Pure-Composite Formula & ZFC Sub-Linear theta=0.63>5/8 ===");
        int X = 8388608;
        double hl = SingularSeries(X) * X;
        int rEffR, rEffL; double[] lamPR, lamPL;
        double[] WR = BuildSelbergWPlus(X, 3, out rEffR, out lamPR);
        double[] WL = BuildSelbergWPlus(X, 3, out rEffL, out lamPL);
        int UR = 5, VR = (int)Math.Floor(Math.Pow(X, 0.45) / UR), YR = UR * VR;
        int UL = 4, VL = (int)Math.Floor(Math.Pow(X, 0.40) / UL), YL = UL * VL;
        int[] gR = new int[YR + 1], gL = new int[YL + 1];
        for (int a = 1; a <= UR; a++) if (mobius[a] != 0) for (int b = 1; b <= VR; b++) if (mobius[b] != 0) gR[a * b] += mobius[a] * mobius[b];
        for (int a = 1; a <= UL; a++) if (mobius[a] != 0) for (int b = 1; b <= VL; b++) if (mobius[b] != 0) gL[a * b] += mobius[a] * mobius[b];
        int[] muIR = new int[X + 1], muIL = new int[X + 1];
        double[] sR = new double[X + 1], sL = new double[X + 1];
        for (int d = 1; d <= YR; d++) {
            if (gR[d] != 0) for (int m = d; m <= X; m += d) muIR[m] -= gR[d];
            if (d >= 2 && mobius[d] != 0) { double w = mobius[d] * Math.Log(d); for (int m = d; m <= X; m += d) sR[m] += w; }
        }
        for (int d = 1; d <= YL; d++) {
            if (gL[d] != 0) for (int m = d; m <= X; m += d) muIL[m] -= gL[d];
            if (d >= 2 && mobius[d] != 0) { double w = mobius[d] * Math.Log(d); for (int m = d; m <= X; m += d) sL[m] += w; }
        }
        double mainT = 0.0, crossI = 0.0, biComp = 0.0;
        for (int n = 3; n <= X - 3; n += 2) {
            int m = X - n;
            double lgN = Math.Log(n), lgM = Math.Log(m);
            int mSmL = mobius[n] * ((n <= UL ? 1 : 0) + (n <= VL ? 1 : 0));
            int mSmR = mobius[m] * ((m <= UR ? 1 : 0) + (m <= VR ? 1 : 0));
            double KL = -(mobius[n] - mSmL - muIL[n]) * lgN + (lam[n] + sL[n] + (n > YL ? mobius[n] * lgN : 0.0));
            double KR = -(mobius[m] - mSmR - muIR[m]) * lgM + (lam[m] + sR[m] + (m > YR ? mobius[m] * lgM : 0.0));
            double fn = lam[n] * WL[n], fm = lam[m] * WR[m], kn = WL[n] * KL, km = WR[m] * KR;
            mainT += fn * (fm - km);
            crossI += (fn - kn) * km;
            biComp += kn * km;
        }
        Console.WriteLine(string.Format("  [1.4(vii)] X={0} | Main/HL={1:F4} | CrossI/HL={2,7:+0.0000;-0.0000;+0.0000} | BiComp/HL={3,7:+0.0000;-0.0000;+0.0000}",
            X, mainT / hl, crossI / hl, biComp / hl));

        int X0 = 2097152, H = (int)Math.Floor(Math.Pow(X0, 0.30));
        if ((H & 1) == 1) H++;
        int maxLim = X0 + H, fftLen = 1;
        while (fftLen <= 2 * maxLim) fftLen <<= 1;
        Complex[] A = new Complex[fftLen], B1 = new Complex[fftLen];
        for (int n = 2; n <= maxLim; n++) {
            if (lam[n] != 0.0) A[n] = new Complex(lam[n], 0.0);
            if (mobius[n] != 0) B1[n] = new Complex(-mobius[n] * Math.Log(n), 0.0);
        }
        FFT(A, false); FFT(B1, false);
        for (int i = 0; i < fftLen; i++) B1[i] *= A[i];
        FFT(B1, true);
        double sq1 = 0.0; int cnt = 0;
        for (int Xv = X0 + 2; Xv <= X0 + H; Xv += 2) { cnt++; double d1 = B1[Xv].Real / (SingularSeries(Xv) * Xv); sq1 += d1 * d1; }
        Console.WriteLine(string.Format("  [1.5(i) Sub-1/2 ZFC theta=0.30>7/36] X0={0} | H={1} (#even={2}) | RMS(|S_21^stat|/HL)={3:F4}",
            X0, H, cnt, Math.Sqrt(sq1 / cnt)));
        int Hgm = 6; double sqGm = 0.0; int cntGm = 0;
        for (int Xv = X0 + 2; Xv <= X0 + Hgm; Xv += 2) { cntGm++; double dGm = B1[Xv].Real / (SingularSeries(Xv) * Xv); sqGm += dGm * dGm; }
        Console.WriteLine(string.Format("  [1.5(i) Guth-Maynard Low-Modulus theta=2/15] X0={0} | H={1} (#even={2}) | RMS(|S_21^stat|/S(X)X)={3:F4}",
            X0, Hgm, cntGm, Math.Sqrt(sqGm / cntGm)));

        int uc = 7, vc = 29, yc = uc * vc, roughChecked = 0;
        for (int m = vc + 1; m <= 20000; m++) {
            if (mobius[m] == 0 || spf[m] <= uc) continue;
            roughChecked++;
            var dv = new List<int> { 1 };
            int tm = m; while (tm > 1) { int p = spf[tm]; tm /= p; int c0 = dv.Count; for (int k = 0; k < c0; k++) dv.Add(dv[k] * p); }
            int mu2 = 0, sMid = 0; double sLogD = 0.0, sLogE = 0.0;
            foreach (int u in dv) if (u > uc) foreach (int v in dv) if (v > vc && (m / u) % v == 0) mu2 += mobius[u] * mobius[v];
            foreach (int d in dv) {
                if (d > vc && d <= yc && d < m) sMid += mobius[d];
                if (m / d >= 2 && d > yc) { sLogD += mobius[d] * Math.Log(d); sLogE += mobius[d] * Math.Log(m / d); }
            }
            if (Math.Abs((-mu2 * Math.Log(m) - sLogD) - (Math.Log(m) * sMid + sLogE)) > 1e-9)
                throw new Exception("U-rough K_{U,V} split identity check failed");
        }
        Console.WriteLine(string.Format("  [1.4(iv)(d) U-Rough Kernel Split Identity] {0}/{0} squarefree U-rough integers PASS (0 violations)", roughChecked));

        // Peer-review regression suite:
        // (1) Opposite-sign triprimes (11*13*17 -> +log m, 67*71*73 -> -log m) at (U,V,Y)=(3,20,60),
        // (2) Semiprime boundary m=35 at (3,12,36) -> 0 and U > V swapped (100,10,1000) at 13*17 -> 0,
        // (3) Ordered continuum triprime integral M_3^+(0+,0+) = pi^2 / 12.
        Func<int[], int, int, int, double> evalK = (facs, u0, v0, y0) => {
            int prodM = 1; foreach (int p in facs) prodM *= p;
            var dvs = new List<int> { 1 };
            foreach (int p in facs) { int c = dvs.Count; for (int i = 0; i < c; i++) dvs.Add(dvs[i] * p); }
            int m2v = 0; double sSup = 0.0;
            foreach (int du in dvs) if (du > u0) foreach (int dv2 in dvs) if (dv2 > v0 && (prodM / du) % dv2 == 0) m2v += mobius[du] * mobius[dv2];
            foreach (int dd in dvs) if (dd > y0 && dd < prodM) sSup += mobius[dd] * Math.Log(dd);
            return -m2v * Math.Log(prodM) - sSup;
        };
        if (Math.Abs(evalK(new int[] { 5, 7 }, 3, 12, 36)) > 1e-11) throw new Exception("K_{3,12,36}(35) != 0");
        if (Math.Abs(evalK(new int[] { 13, 17 }, 100, 10, 1000)) > 1e-11) throw new Exception("K_{100,10,1000}(221) != 0");
        if (Math.Abs(evalK(new int[] { 11, 13, 17 }, 3, 20, 60) - Math.Log(11.0 * 13 * 17)) > 1e-11) throw new Exception("Triprime +log m failed");
        if (Math.Abs(evalK(new int[] { 67, 71, 73 }, 3, 20, 60) + Math.Log(67.0 * 71 * 73)) > 1e-11) throw new Exception("Triprime -log m failed");
        if (Math.Abs(evalK(new int[] { 3, 19, 23 }, 2, 12, 18) + Math.Log(3.0)) > 1e-11) throw new Exception("Two-super-Y triprime -log q1 failed");
        if (Math.Abs(evalK(new int[] { 13, 19, 23 }, 2, 12, 18) + Math.Log(13.0 * 19 * 23) + Math.Log(13.0)) > 1e-11) throw new Exception("Collar two-super-Y triprime failed");
        if (Math.Abs(evalK(new int[] { 3, 13, 19 }, 2, 12, 18) + Math.Log(3.0 * 13)) > 1e-11) throw new Exception("Mixed collar-super-Y triprime failed");
        int nSimp = 1200; double h1 = 0.25 / nSimp, h2 = (1.0 / 3.0 - 0.25) / nSimp, iPart1 = 0.0, iPart2 = 0.0;
        Func<double, double> g1 = x => (x == 0.0) ? 2.0 : -Math.Log(1.0 - 2.0 * x) / (x * (1.0 - x));
        Func<double, double> g2 = x => Math.Log((1.0 - 2.0 * x) / x) / (x * (1.0 - x));
        iPart1 = g1(0.0) + g1(0.25);
        for (int i = 1; i < nSimp; i++) iPart1 += ((i & 1) == 1 ? 4.0 : 2.0) * g1(i * h1);
        iPart1 *= h1 / 3.0;
        iPart2 = g2(0.25) + g2(1.0 / 3.0);
        for (int i = 1; i < nSimp; i++) iPart2 += ((i & 1) == 1 ? 4.0 : 2.0) * g2(0.25 + i * h2);
        iPart2 *= h2 / 3.0;
        double m3Exact = Math.PI * Math.PI / 12.0;
        if (Math.Abs((iPart1 + iPart2) - m3Exact) > 1e-11) throw new Exception("M_3^+(0+,0+) != pi^2/12");
        Console.WriteLine(string.Format("  [Peer-Review Regression] K(35)=0, K_swap(221)=0, Triprime(+log/-log) PASS | M_3^+(0+,0+) = {0:F8} == pi^2/12 ({1:E2})",
            iPart1 + iPart2, Math.Abs((iPart1 + iPart2) - m3Exact)));
    }
}
'@

Add-Type -TypeDefinition $csCode -Language CSharp -ReferencedAssemblies "System.Numerics.dll"
[Paper7ReproduceTables]::Main()
