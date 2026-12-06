from fractions import Fraction as Fr
from common import c_exact as c, W_exact
W = W_exact() ** 8
c12, c13, c14 = c(12), c(13), c(14)
ok = True
def t(name, v):
    global ok; print(name, v); ok &= v
t("Ka", W**182 * c14**767 <= c13**826)
t("Kb1", W**168 * c12**826 <= c14**708)
t("Kb2", W**156 * c12**767 <= c13**708)
t("Kc0", c12**826 <= W**168 * c14**708)
for a in (1,2,3,4):
    t("Kc%d"%a, (W**168*c14**708)**a * (W**182*c14**767)**(14-2*a) <= (c12**826)**a * (c13**826)**(14-2*a))
print("PASS" if ok else "FAIL")
import sys; sys.exit(0 if ok else 1)
