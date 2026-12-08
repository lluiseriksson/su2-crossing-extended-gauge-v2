"""Generate two publication-grade vector PDF figures for ARR-2026-0JTZHGRV1C8G98TM (v2)."""
from __future__ import annotations

import pathlib
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch


def make_fig1(out_path: pathlib.Path) -> None:
    """Figure 1: Principal-bundle quotient architecture, regularity descent, and
    four-observable crossing trichotomy (clean layout, zero label overlap)."""
    fig, ax = plt.subplots(figsize=(10.5, 5.2))
    ax.set_xlim(0, 10.5)
    ax.set_ylim(0, 5.2)
    ax.axis("off")

    def box(x, y, w, h, title, body, fc="#F5F8FC", ec="#1F4E79", lw=1.4, title_color="#102A43"):
        p = FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.06,rounding_size=0.10",
            facecolor=fc, edgecolor=ec, linewidth=lw
        )
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 0.24, title, ha="center", va="top",
                fontsize=9.5, fontweight="bold", color=title_color)
        ax.text(x + w / 2, y + (h - 0.34) / 2, body, ha="center", va="center",
                fontsize=8.2, color="#1F2933", linespacing=1.32)

    def arrow(x1, y1, x2, y2, label="", rad=0.0, color="#1F4E79", ls="-", lx=0.0, ly=0.0):
        arr = FancyArrowPatch(
            (x1, y1), (x2, y2),
            connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-|>,head_length=6.5,head_width=3.6",
            linewidth=1.35, linestyle=ls, color=color
        )
        ax.add_patch(arr)
        if label:
            mx, my = (x1 + x2) / 2 + lx, (y1 + y2) / 2 + ly
            ax.text(mx, my, label, ha="center", va="center", fontsize=8.0,
                    color=color, fontweight="bold",
                    bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="none", alpha=0.92))

    # Top row: principal bundle & trivialization
    ax.text(5.25, 5.02, "A. General-Group Principal Bundle & Analytic Descent  (Thms 1.1–1.12, 2.1)",
            ha="center", va="top", fontsize=10.2, fontweight="bold", color="#102A43")

    box(0.25, 3.15, 2.75, 1.50,
        r"Four-Edge Chart $G^4$",
        r"$a = (a_1, a_2, a_3, a_4)$" + "\n"
        r"Free right $G_{\mathrm{ext}}=G\times G$ action" + "\n"
        r"$O_x(a),\, E_y(a)$ commute; $V_x = E_x\circ O_x$" + "\n"
        r"Haar measure $\mu_H^{\otimes 4}$",
        fc="#EEF4FB", ec="#1F4E79")

    box(3.85, 3.15, 2.75, 1.50,
        r"Trivialization $G^2 \times G^2$",
        r"$\Psi(a) = ((u,v),\,(a_4,a_3))$" + "\n"
        r"$u=a_2 a_4^{-1},\; v=a_1 a_3^{-1}$" + "\n"
        r"Fiber equivariance: $(g_e y, g_o x)$" + "\n"
        r"$\Psi_*\mu_H^{\otimes 4} = \mu_H^{\otimes 2}\!\otimes\!\mu_H^{\otimes 2}$",
        fc="#F2F9F4", ec="#1E6B43")

    box(7.45, 3.15, 2.80, 1.50,
        r"Ward Quotient Chart $G^2$",
        r"$(u,v) = r(a) \in G^2$" + "\n"
        r"Global section $s(u,v)=(v,u,1,1)$" + "\n"
        r"$C^k, L^p, \mathcal{O}$ descent: $f = \bar f \circ r$" + "\n"
        r"$\int_{G^4} f\,d\mu_H^{\otimes 4} = \int_{G^2}\bar f\,d\mu_H^{\otimes 2}$",
        fc="#FDF6EC", ec="#9C5700")

    arrow(3.02, 3.92, 3.83, 3.92, label=r"$\Psi$ (bij.)", color="#1E6B43", ly=0.22)
    arrow(3.83, 3.55, 3.02, 3.55, label=r"$\Psi^{-1}$", color="#1E6B43", ly=-0.22)
    arrow(6.62, 3.92, 7.43, 3.92, label=r"$\mathrm{pr}_1$", color="#9C5700", ly=0.22)
    arrow(7.45, 3.22, 3.00, 3.22, label=r"section $s$ ($r\circ s=\mathrm{id}$)", rad=0.14, color="#1F4E79", ls="--", ly=-0.42)

    # Bottom row: four-observable trichotomy & verification boundary
    ax.text(5.25, 2.42, "B. Crossing-Observable Invariance Trichotomy & Makeenko–Migdal Boundary  (Thms 2.4–2.10, 4.4–4.6)",
            ha="center", va="top", fontsize=10.2, fontweight="bold", color="#102A43")

    box(0.25, 0.25, 3.25, 1.85,
        r"Extended-Invariant Span ($\mathrm{SU}(2)$)",
        r"$W_{\alpha,\beta}(a) = W^{(2)}_{\beta,\alpha}(r(a))$  (single-trace)" + "\n"
        r"$W^{\mathrm{split}}_{\alpha,\beta}(a) = \mathrm{tr}_2(\beta u)\,\mathrm{tr}_2(\alpha v)$" + "\n"
        r"$W^{\mathrm{rev}}_{\alpha,\beta}(a) = \mathrm{tr}_2(\beta u (\alpha v)^{-1})$" + "\n"
        r"$\mathrm{SU}(2)$ skein: $W + W^{\mathrm{rev}} = 2 W^{\mathrm{split}}$" + "\n"
        r"(fails $\forall N\geq 3$: defect $16(N-2)/N^2 > 0$)",
        fc="#EEF4FB", ec="#1F4E79")

    box(3.80, 0.25, 3.10, 1.85,
        r"Vertex-Only Breaking ($W^{\mathrm{cross}}$)",
        r"$W^{\mathrm{cross}}_{\alpha,\beta} = \mathrm{tr}_2(a_3^{-1}\beta a_2)\,\mathrm{tr}_2(a_4^{-1}\alpha a_1)$" + "\n"
        r"$V_x$-invariant, breaks $O_x$ & $E_y$" + "\n"
        r"Orbit projection: $\Pi_{\mathrm{ext}}(W^{\mathrm{cross}})=\frac{1}{4}W$" + "\n"
        r"Two-petal heat kernel:" + "\n"
        r"$\Pi_{\mathrm{ext}}\rho_{t_1,t_2} = p_{t_1+t_2}(\beta u \alpha v)$",
        fc="#FDF2F2", ec="#A61B1B", title_color="#7A1111")

    box(7.20, 0.25, 3.05, 1.85,
        r"Open Makeenko–Migdal Inputs",
        r"1. Arbitrary embedded planar" + "\n"
        r"   cellulation $\to$ local chart" + "\n"
        r"2. Four-face weak heat-kernel" + "\n"
        r"   area variation ($\kappa = 2$)" + "\n"
        r"[Not claimed in this paper]",
        fc="#F8F9FA", ec="#6B7280", lw=1.2)
    # Draw dashed border highlight on open box
    p_dash = FancyBboxPatch(
        (7.20, 0.25), 3.05, 1.85,
        boxstyle="round,pad=0.06,rounding_size=0.10",
        facecolor="none", edgecolor="#4B5563", linewidth=1.3, linestyle="--"
    )
    ax.add_patch(p_dash)

    arrow(3.80, 1.18, 3.52, 1.18, label=r"$\Pi_{\mathrm{ext}}$", color="#A61B1B", ly=0.26)
    arrow(6.92, 1.18, 7.18, 1.18, label="", color="#6B7280", ls=":")

    fig.tight_layout(pad=0.2)
    fig.savefig(out_path, format="pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_path: pathlib.Path) -> None:
    """Figure 2: (Left) All-N >= 3 SU(N) trace-skein obstruction defect 16(N-2)/N^2;
    (Right) Adjoint-twist gap of bare mixed edge operator along geodesic h(theta) = exp(theta X_3)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.0))

    # Panel A: All-N >= 3 SU(N) skein defect
    ns = list(range(2, 13))
    defects = [16.0 * (n - 2) / (n * n) for n in ns]
    colors = ["#1E6B43" if n == 2 else "#1F4E79" for n in ns]
    bars = ax1.bar(ns, defects, color=colors, edgecolor="#102A43", linewidth=0.9, width=0.65)
    ax1.axhline(0.0, color="#102A43", linewidth=0.8)
    ax1.set_xticks(ns)
    ax1.set_xlabel(r"Special unitary rank $N$ in $\mathrm{SU}(N)$", fontsize=9.5)
    ax1.set_ylabel(r"Trace-skein defect $\Delta_N = \frac{16(N-2)}{N^2}$", fontsize=9.5)
    ax1.set_title(r"A. Exact $\mathrm{SU}(N)$ Trace-Skein Obstruction (Thm 2.9)", fontsize=10.0, fontweight="bold")
    ax1.set_ylim(0, 2.35)
    ax1.grid(axis="y", linestyle=":", alpha=0.55)

    for n, d in [(2, 0.0), (3, 16/9), (4, 2.0), (5, 48/25), (8, 1.5), (10, 32/25)]:
        lbl = "0\n(exact)" if n == 2 else (r"$2$" if n == 4 else (r"$16/9$" if n == 3 else (r"$48/25$" if n == 5 else (r"$3/2$" if n == 8 else r"$32/25$"))))
        ax1.text(n, d + 0.06, lbl, ha="center", va="bottom", fontsize=7.8,
                 color="#1E6B43" if n == 2 else "#102A43", fontweight="bold" if n in (2, 4) else "normal")

    # Panel B: Bare mixed operator vs geodesic relative gauge angle theta in [0, 2*pi]
    # Fix u = (3/5, 4/5, 0, 0), v = (1/2, 1/2, 1/2, 1/2), alpha = beta = I,
    # a_3 = I, a_4 = exp(theta X_3) = (cos(theta/2), 0, 0, sin(theta/2)) so h = a_3 a_4^{-1} = (cos(t/2), 0, 0, -sin(t/2)).
    # Compute bareMixedW4(theta) = (1/4) tr2(u v) - tr2(u h^{-1}) tr2(h v) vs wardOpM12 = (1/4) tr2(u v) - tr2(u) tr2(v)!
    #Wait: check! a_3^{-1} a_2 = a_3^{-1} (u a_4) = h^{-1} u ... with a_3 = I, a_4 = h^{-1}:
    # a_2 = u a_4 = u h^{-1}, a_1 = v a_3 = v.
    # Then a_3^{-1} a_2 = u h^{-1} and a_4^{-1} a_1 = h v!
    # Check at h = ±I: W_cross = tr2(±u) tr2(±v) = tr2(u) tr2(v) = W_split, so bareMixed = wardOpM12!
    def qm(p, q):
        return (
            p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
            p[0]*q[1] + p[1]*q[0] - p[2]*q[3] + p[3]*q[2],
            p[0]*q[2] + p[2]*q[0] - p[3]*q[1] + p[1]*q[3],
            p[0]*q[3] + p[3]*q[0] - p[1]*q[2] + p[2]*q[1],
        )
    def qc(q):
        return (q[0], -q[1], -q[2], -q[3])

    u = (0.6, 0.8, 0.0, 0.0)
    v = (0.5, 0.5, 0.5, 0.5)
    w4_val = qm(u, v)[0]
    wsplit_val = u[0] * v[0]
    ward_val = 0.25 * w4_val - wsplit_val

    thetas = [2.0 * math.pi * i / 360.0 for i in range(361)]
    bare_vals = []
    for th in thetas:
        h = (math.cos(th / 2.0), 0.0, 0.0, -math.sin(th / 2.0))
        wcross = qm(u, qc(h))[0] * qm(h, v)[0]
        bare_vals.append(0.25 * w4_val - wcross)

    ax2.plot([t / math.pi for t in thetas], bare_vals, color="#A61B1B", linewidth=2.0,
             label=r"Bare mixed $\sum_k D_{1,k}D_{2,k}W$ (gauge-twisted)")
    ax2.axhline(ward_val, color="#1F4E79", linewidth=1.6, linestyle="--",
                label=r"Ward operator $M_{12}W^{(2)}(r(a))$ (on-slice)")
    ax2.axhline(0.0, color="#1E6B43", linewidth=1.3, linestyle=":",
                label=r"Orbit average $\Pi_{\mathrm{ext}}(\sum_k D_{1,k}D_{2,k}W) = 0$")
    ax2.scatter([0.0, 2.0], [ward_val, ward_val], color="#1F4E79", zorder=5, s=36)
    ax2.annotate(r"Center $h=\pm I$", xy=(0.0, ward_val), xytext=(0.24, ward_val - 0.095),
                 arrowprops=dict(arrowstyle="->", color="#1F4E79", lw=1.0),
                 fontsize=8.0, color="#1F4E79", fontweight="bold")
    ax2.set_xlabel(r"Relative gauge rotation $\theta / \pi$ along $h(\theta) = \exp(-\theta X_3)$", fontsize=9.5)
    ax2.set_ylabel("Operator value on fixed quotient $(u, v)$", fontsize=9.5)
    ax2.set_title(r"B. $\mathrm{SO}(3)$ Adjoint-Twist & Orbit Vanishing (Thms 3.8–4.5)", fontsize=10.0, fontweight="bold")
    ax2.set_xlim(0, 2.0)
    ax2.grid(True, linestyle=":", alpha=0.55)
    ax2.legend(loc="upper right", fontsize=7.6, framealpha=0.95)

    fig.tight_layout(pad=0.9)
    fig.savefig(out_path, format="pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    fig_dir = repo_root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(fig_dir / "fig1_bundle_and_trichotomy.pdf")
    make_fig2(fig_dir / "fig2_adjoint_twist_and_orbit_collapse.pdf")
    print("Generated both vector PDF figures cleanly.")


if __name__ == "__main__":
    main()
