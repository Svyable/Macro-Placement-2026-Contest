import numpy as np
import torch
from macro_place.benchmark import Benchmark


class FalconPlacer:
    def place(self, benchmark: Benchmark) -> torch.Tensor:
        resolved = self._resolve(benchmark.macro_positions.clone(), benchmark)
        if self._count_overlaps(resolved, benchmark) == 0:
            return resolved
        patched = self._patch(resolved, benchmark)
        if self._count_overlaps(patched, benchmark) == 0:
            return patched
        return self._legalize(benchmark.macro_positions.clone(), benchmark)

    def _count_overlaps(self, placement: torch.Tensor, benchmark: Benchmark) -> int:
        n = benchmark.num_hard_macros
        if n < 2:
            return 0
        pos = placement[:n].numpy()
        w = benchmark.macro_sizes[:n, 0].numpy()
        h = benchmark.macro_sizes[:n, 1].numpy()
        count = 0
        for i in range(n):
            for j in range(i + 1, n):
                ox = max(0.0, (w[i] + w[j]) / 2.0 - abs(pos[i, 0] - pos[j, 0]))
                oy = max(0.0, (h[i] + h[j]) / 2.0 - abs(pos[i, 1] - pos[j, 1]))
                if ox > 0 and oy > 0:
                    count += 1
        return count

    def _resolve(self, placement: torch.Tensor, benchmark: Benchmark) -> torch.Tensor:
        n_hard = benchmark.num_hard_macros
        if n_hard < 2:
            return placement
        result = placement.clone()
        sizes = benchmark.macro_sizes
        fixed = benchmark.macro_fixed
        cw, ch = float(benchmark.canvas_width), float(benchmark.canvas_height)
        hw = sizes[:n_hard, 0] / 2
        hh = sizes[:n_hard, 1] / 2
        x = result[:n_hard, 0]
        y = result[:n_hard, 1]

        for _ in range(500):
            dx = (x.unsqueeze(0) - x.unsqueeze(1)).abs()
            w_sum = hw.unsqueeze(0) + hw.unsqueeze(1)
            ovl_x = torch.where(w_sum - dx > 0, w_sum - dx, torch.zeros_like(dx))
            dy = (y.unsqueeze(0) - y.unsqueeze(1)).abs()
            h_sum = hh.unsqueeze(0) + hh.unsqueeze(1)
            ovl_y = torch.where(h_sum - dy > 0, h_sum - dy, torch.zeros_like(dy))
            tri = torch.triu((ovl_x > 0) & (ovl_y > 0), diagonal=1)
            if not tri.any():
                break
            fx, fy = torch.zeros(n_hard), torch.zeros(n_hard)
            pi, pj = torch.where(tri)
            ox, oy = ovl_x[pi, pj], ovl_y[pi, pj]
            total = ox + oy + 1e-10
            x_frac, y_frac = oy / total, ox / total
            dx = x[pi] - x[pj]
            sx = torch.where(dx > 0, 1.0, -1.0)
            dy = y[pi] - y[pj]
            sy = torch.where(dy > 0, 1.0, -1.0)
            fx.scatter_add_(0, pi, (ox * 0.5 + 0.001) * x_frac * 0.5 * sx)
            fx.scatter_add_(0, pj, -(ox * 0.5 + 0.001) * x_frac * 0.5 * sx)
            fy.scatter_add_(0, pi, (oy * 0.5 + 0.001) * y_frac * 0.5 * sy)
            fy.scatter_add_(0, pj, -(oy * 0.5 + 0.001) * y_frac * 0.5 * sy)
            if fixed is not None:
                fx[fixed[:n_hard]] = 0
                fy[fixed[:n_hard]] = 0
            x += fx * 0.3
            y += fy * 0.3
            x.clamp_(hw, cw - hw)
            y.clamp_(hh, ch - hh)
        return result

    def _patch(self, resolved: torch.Tensor, benchmark: Benchmark) -> torch.Tensor:
        n_hard = benchmark.num_hard_macros
        sizes = benchmark.macro_sizes[:n_hard]
        fixed = benchmark.macro_fixed[:n_hard] if benchmark.macro_fixed is not None else None

        hw = sizes[:, 0] / 2
        hh = sizes[:, 1] / 2
        xr, yr = resolved[:n_hard, 0], resolved[:n_hard, 1]

        w_sum = hw.unsqueeze(0) + hw.unsqueeze(1)
        h_sum = hh.unsqueeze(0) + hh.unsqueeze(1)
        olx = w_sum - (xr.unsqueeze(0) - xr.unsqueeze(1)).abs()
        oly = h_sum - (yr.unsqueeze(0) - yr.unsqueeze(1)).abs()
        tri = torch.triu((olx > 0) & (oly > 0), diagonal=1)

        to_move = set()
        for i in range(n_hard):
            for j in range(i + 1, n_hard):
                if tri[i, j]:
                    if sizes[i, 0] * sizes[i, 1] <= sizes[j, 0] * sizes[j, 1]:
                        to_move.add(i)
                    else:
                        to_move.add(j)

        if not to_move:
            return resolved

        sn = sizes.numpy()
        half_w = sn[:, 0] / 2
        half_h = sn[:, 1] / 2
        cw = float(benchmark.canvas_width)
        ch = float(benchmark.canvas_height)
        sep_x = (sn[:, 0:1] + sn[:, 0]) / 2
        sep_y = (sn[:, 1:2] + sn[:, 1]) / 2
        orig_np = benchmark.macro_positions[:n_hard].numpy()
        pn = resolved[:n_hard].numpy().copy()
        placed = np.ones(n_hard, dtype=bool)
        for idx in to_move:
            placed[idx] = False
        if fixed is not None:
            for idx in range(n_hard):
                if fixed[idx]:
                    placed[idx] = True

        order = sorted(to_move, key=lambda i: -sn[i, 0] * sn[i, 1])
        for idx in order:
            step = max(sn[idx, 0], sn[idx, 1]) * 0.25
            best = pn[idx].copy()
            best_d = float('inf')
            found = False
            for r in range(1, 250):
                for dxm in range(-r, r + 1):
                    for dym in range(-r, r + 1):
                        if abs(dxm) != r and abs(dym) != r:
                            continue
                        cx = np.clip(orig_np[idx, 0] + dxm * step, half_w[idx], cw - half_w[idx])
                        cy = np.clip(orig_np[idx, 1] + dym * step, half_h[idx], ch - half_h[idx])
                        da = np.abs(cx - pn[:, 0])
                        db = np.abs(cy - pn[:, 1])
                        if ((da < sep_x[idx]) & (db < sep_y[idx]) & placed).any():
                            continue
                        d = (cx - orig_np[idx, 0]) ** 2 + (cy - orig_np[idx, 1]) ** 2
                        if d < best_d:
                            best_d = d
                            best = np.array([cx, cy])
                            found = True
                if found:
                    break
            pn[idx] = best
            placed[idx] = True

        result = resolved.clone()
        result[:n_hard] = torch.tensor(pn, dtype=torch.float32)
        return result

    def _legalize(self, placement: torch.Tensor, benchmark: Benchmark) -> torch.Tensor:
        n_hard = benchmark.num_hard_macros
        sizes = benchmark.macro_sizes[:n_hard].numpy()
        half_w = sizes[:, 0] / 2
        half_h = sizes[:, 1] / 2
        cw = float(benchmark.canvas_width)
        ch = float(benchmark.canvas_height)
        fixed = benchmark.macro_fixed[:n_hard].numpy() if benchmark.macro_fixed is not None else np.zeros(n_hard, dtype=bool)
        sep_x = (sizes[:, 0:1] + sizes[:, 0]) / 2
        sep_y = (sizes[:, 1:2] + sizes[:, 1]) / 2
        pos_np = placement[:n_hard].numpy().copy()
        legal = pos_np.copy()
        placed = np.zeros(n_hard, dtype=bool)
        areas = sizes[:, 0] * sizes[:, 1]
        order = sorted(range(n_hard), key=lambda i: -areas[i])

        for idx in order:
            if fixed[idx]:
                placed[idx] = True
                continue
            if placed.any():
                dx = np.abs(legal[idx, 0] - legal[:, 0])
                dy = np.abs(legal[idx, 1] - legal[:, 1])
                if not ((dx < sep_x[idx]) & (dy < sep_y[idx]) & placed).any():
                    placed[idx] = True
                    continue
            step = max(sizes[idx, 0], sizes[idx, 1]) * 0.25
            best_pos = legal[idx].copy()
            best_dist = float("inf")
            found = False
            for r in range(1, 250):
                for dxm in range(-r, r + 1):
                    for dym in range(-r, r + 1):
                        if abs(dxm) != r and abs(dym) != r:
                            continue
                        cx = np.clip(pos_np[idx, 0] + dxm * step, half_w[idx], cw - half_w[idx])
                        cy = np.clip(pos_np[idx, 1] + dym * step, half_h[idx], ch - half_h[idx])
                        da = np.abs(cx - legal[:, 0])
                        db = np.abs(cy - legal[:, 1])
                        if ((da < sep_x[idx]) & (db < sep_y[idx]) & placed).any():
                            continue
                        d = (cx - pos_np[idx, 0]) ** 2 + (cy - pos_np[idx, 1]) ** 2
                        if d < best_dist:
                            best_dist = d
                            best_pos = np.array([cx, cy])
                            found = True
                if found:
                    break
            legal[idx] = best_pos
            placed[idx] = True

        result = placement.clone()
        result[:n_hard] = torch.tensor(legal, dtype=torch.float32)
        return result
