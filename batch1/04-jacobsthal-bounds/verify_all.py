#!/usr/bin/env python3
"""Master verification entrypoint for Jacobsthal Edition V2.50."""
import os, subprocess, sys

root = os.path.dirname(os.path.abspath(__file__))
cmds = [
    [sys.executable, os.path.join(root, "check_certificate.py"), os.path.join(root, "certificates", "upper_bounds_1_to_434.json")],
    [sys.executable, os.path.join(root, "audit_analytic_constants.py")],
]
for cmd in cmds:
    print("Running:", " ".join(cmd), flush=True)
    res = subprocess.run(cmd, check=False)
    if res.returncode != 0:
        sys.exit(res.returncode)
print("ALL V2.50 PYTHON VERIFICATION CHECKS PASSED.")
