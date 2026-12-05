import json
import pathlib
from fractions import Fraction
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

repo = pathlib.Path(__file__).resolve().parent.parent
cert_v = json.loads((repo / "certs" / "cert_q3_minus_v.json").read_text(encoding="utf-8"))
cert_e = json.loads((repo / "certs" / "cert_q3_minus_e.json").read_text(encoding="utf-8"))

pi_v = float(Fraction(cert_v["exact_numerator_DEN4"], cert_v["DEN4"]))
pi_e = float(Fraction(cert_e["exact_numerator_DEN4"], cert_e["DEN4"]))
pi_q3 = 214987249 / 256000000

def make_env_fn(cert):
    S = cert["scale_S"]
    pi_f = float(Fraction(cert["exact_numerator_DEN4"], cert["DEN4"]))
    fn = cert["finite_n_raw"]
    c01 = fn["d01_max"] / (S * S)
    c12 = fn["d12_max"] / (S * S)
    c23 = fn["d23_max"] / (16 * S * S)
    c02_ov1 = 4 * fn["d02_max"] / (S * S)
    c02_dg = 2 * fn["d02_max"] / (S * S)
    return lambda n: pi_f + c01 / (n - 1) + c12 / (n - 2) + (c23 + c02_ov1) / (n - 3) + c02_dg / ((n - 2) * (n - 3))

Bv = make_env_fn(cert_v)
Be = make_env_fn(cert_e)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.0,
    "figure.dpi": 300,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

# Panel (a): Hierarchy & Strict Edge-Turan Separation
labels = [r"$Q_3 \setminus v$" + "\n(9 edges)", r"$Q_3 \setminus e$" + "\n(11 edges)", r"$Q_3$" + "\n(12 edges)"]
x = np.arange(3)
lbs = [2 / 3, 2 / 3, 3 / 4]
q3_ubs = [0.707236, 0.788128, 0.852885]
q4_ubs = [pi_v, pi_e, pi_q3]

# Plot allowed intervals [lb, q4_ub]
for i in range(3):
    ax1.bar(x[i], q4_ubs[i] - lbs[i], bottom=lbs[i], width=0.42,
            color=["#1f77b4", "#ff7f0e", "#7f7f7f"][i], alpha=0.28, edgecolor=["#1f77b4", "#ff7f0e", "#555555"][i], linewidth=1.3)
    ax1.plot([x[i] - 0.25, x[i] + 0.25], [lbs[i], lbs[i]], color="#2ca02c", lw=2.2)
    ax1.plot([x[i] - 0.25, x[i] + 0.25], [q3_ubs[i], q3_ubs[i]], color="#888888", lw=1.4, ls="--")
    ax1.plot([x[i] - 0.25, x[i] + 0.25], [q4_ubs[i], q4_ubs[i]], color="#d62728", lw=2.4)
    ax1.text(x[i], q4_ubs[i] - 0.005, f"{q4_ubs[i]:.4f}", ha="center", va="top", fontsize=8.5, fontweight="bold", color="#b01010")

ax1.axhline(0.75, color="#2ca02c", ls=":", lw=1.3, alpha=0.85)
ax1.axhline(0.70, color="#1f77b4", ls=":", lw=1.1, alpha=0.75)
ax1.annotate("Strict separation:\n" + r"$\pi_e(Q_3 \setminus v) < 7/10 < 3/4 \leq \pi_e(Q_3)$",
             xy=(0.22, pi_v), xytext=(0.48, 0.625),
             arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.1),
             fontsize=8.0, color="#0d4f8b", bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#1f77b4", alpha=0.9))

# Legend handles
ax1.plot([], [], color="#d62728", lw=2.4, label=r"Certified $Q_4$ upper bound")
ax1.plot([], [], color="#888888", lw=1.4, ls="--", label=r"$Q_3$ flag-algebra baseline")
ax1.plot([], [], color="#2ca02c", lw=2.2, label=r"Polychromatic lower bound ($2/3$, $3/4$)")

ax1.set_xticks(x)
ax1.set_xticklabels(labels)
ax1.set_ylim(0.60, 0.90)
ax1.set_ylabel(r"Edge Turán density $\pi_e(G)$")
ax1.set_title(r"(a) Punctured $Q_3$ Hierarchy & Strict Separation")
ax1.grid(axis="y", alpha=0.25)
ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

# Panel (b): Explicit All-n Finite Envelopes B_v(n) and B_e(n)
ns = np.unique(np.concatenate([np.arange(15, 200, 1), np.geomspace(200, 50000, 300).astype(int)]))
ax2.plot(ns, [Be(n) for n in ns], color="#ff7f0e", lw=2.0, label=r"$B_e(n)$ for $Q_3 \setminus e$")
ax2.plot(ns, [Bv(n) for n in ns], color="#1f77b4", lw=2.2, label=r"$B_v(n)$ for $Q_3 \setminus v$")

ax2.axhline(5 / 6, color="#666666", ls="--", lw=1.1, label=r"$Q_3$-averaging ($5/6$)")
ax2.axhline(0.77, color="#ff7f0e", ls=":", lw=1.1, alpha=0.85, label=r"$77/100$ ($B_e$ asymp. target)")
ax2.axhline(0.75, color="#2ca02c", ls="-.", lw=1.2, label=r"$\pi_e(Q_3)$ lower bound ($3/4$)")
ax2.axhline(0.70, color="#1f77b4", ls=":", lw=1.2, label=r"$7/10$ ($B_v$ asymp. target)")
ax2.axhline(2 / 3, color="#2ca02c", ls="--", lw=1.0, alpha=0.6, label=r"Polychromatic LB ($2/3$)")

ax2.set_xscale("log")
ax2.set_xlim(15, 50000)
ax2.set_ylim(0.65, 0.92)
ax2.set_xlabel(r"Hypercube dimension $n$ (log scale)")
ax2.set_ylabel(r"Upper bound on $\mathrm{ex}(Q_n, G) / |E(Q_n)|$")
ax2.set_title(r"(b) Explicit All-$n$ Envelopes $B_v(n)$ and $B_e(n)$")
ax2.grid(True, which="both", alpha=0.22)
ax2.legend(loc="upper right", ncol=1, frameon=True, framealpha=0.92)

plt.tight_layout()
out_dir = repo / "paper" / "figures"
out_dir.mkdir(parents=True, exist_ok=True)
fig.savefig(out_dir / "punctured_q3_edge_bounds.pdf", bbox_inches="tight")
fig.savefig(out_dir / "punctured_q3_edge_bounds.png", dpi=200, bbox_inches="tight")
print("Saved punctured_q3_edge_bounds.pdf/.png successfully!")
