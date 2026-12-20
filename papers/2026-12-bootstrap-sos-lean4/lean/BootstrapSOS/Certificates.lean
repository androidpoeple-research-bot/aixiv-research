/-
  BootstrapSOS/Certificates.lean
  Exact rational Hankel-SOS & Bernstein certificates generated from certificates.json.
  Zero floating-point numbers; verified by pure Lean 4 kernel in BootstrapSOS/Proofs.lean.
-/
import BootstrapSOS.Engine

namespace BootstrapSOS

def cert_AHO_g_1_4 : QMCertQ where
  mu := Q.ofNat 1
  g := Q.rat (1) 4
  hg := by decide
  e_tail := Q.ofNat 0
  e_lb := Q.rat (227) 200
  k_max := 5
  subintervals := [
    ⟨Q.ofNat 0, Q.rat (227) 800, [⟨Q.ofNat 1, true, [Q.rat (1) 12, Q.rat (-5) 14, Q.ofNat 1, Q.rat (-1) 3]⟩]⟩,
    ⟨Q.rat (227) 800, Q.rat (681) 1600, [⟨Q.rat (71) 24, false, [Q.ofInt (-1), Q.rat (3) 4]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 4, Q.rat (-5) 11, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (681) 1600, Q.rat (227) 400, [⟨Q.rat (4911) 995, false, [Q.ofInt (-1), Q.rat (11) 16]⟩, ⟨Q.ofNat 1, true, [Q.rat (-3) 17, Q.rat (-17) 19, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (227) 400, Q.rat (2043) 3200, [⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (-1) 11, Q.ofNat 1, Q.rat (-13) 15]⟩]⟩,
    ⟨Q.rat (2043) 3200, Q.rat (227) 320, [⟨Q.rat (106) 827, true, [Q.rat (-2) 55, Q.rat (7) 69, Q.ofInt (-1), Q.rat (68) 89, Q.rat (-1) 55]⟩, ⟨Q.ofNat 1, true, [Q.rat (3) 80, Q.rat (-8) 75, Q.ofNat 1, Q.rat (-25) 34, Q.rat (1) 91]⟩]⟩,
    ⟨Q.rat (227) 320, Q.rat (4767) 6400, [⟨Q.rat (225) 817, true, [Q.rat (-1) 31, Q.rat (7) 67, Q.ofInt (-1), Q.rat (7) 10, Q.rat (-2) 81]⟩, ⟨Q.ofNat 1, true, [Q.rat (3) 91, Q.rat (-1) 9, Q.ofNat 1, Q.rat (-2) 3, Q.rat (1) 61]⟩]⟩,
    ⟨Q.rat (4767) 6400, Q.rat (2497) 3200, [⟨Q.rat (479) 778, true, [Q.rat (1) 20, Q.rat (-2) 19, Q.ofNat 1, Q.rat (-2) 3, Q.rat (1) 20]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (-2) 17, Q.ofNat 1, Q.rat (-5) 8, Q.ofNat 0]⟩]⟩,
    ⟨Q.rat (2497) 3200, Q.rat (5221) 6400, [⟨Q.rat (787) 973, true, [Q.rat (1) 20, Q.rat (-1) 9, Q.ofNat 1, Q.rat (-7) 11, Q.rat (1) 20]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (-2) 17, Q.ofNat 1, Q.rat (-3) 5, Q.ofNat 0]⟩]⟩,
    ⟨Q.rat (5221) 6400, Q.rat (681) 800, [⟨Q.rat (463) 1000, true, [Q.rat (2) 97, Q.rat (-11) 95, Q.ofNat 1, Q.rat (-47) 77, Q.rat (3) 83]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 47, Q.rat (-5) 39, Q.ofNat 1, Q.rat (-13) 23, Q.rat (2) 79]⟩]⟩,
    ⟨Q.rat (681) 800, Q.rat (11123) 12800, [⟨Q.rat (1036) 915, false, [Q.rat (-5) 12, Q.ofNat 1, Q.rat (-7) 20]⟩, ⟨Q.ofNat 1, true, [Q.rat (5) 17, Q.rat (-9) 11, Q.ofInt (-1), Q.rat (6) 11]⟩]⟩,
    ⟨Q.rat (11123) 12800, Q.rat (227) 256, [⟨Q.rat (1274) 873, false, [Q.rat (-3) 7, Q.ofNat 1, Q.rat (-1) 3]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 4, Q.rat (-5) 9, Q.ofInt (-1), Q.rat (9) 19]⟩]⟩,
    ⟨Q.rat (227) 256, Q.rat (11577) 12800, [⟨Q.ofNat 1, true, [Q.rat (1) 87, Q.rat (-4) 29, Q.ofNat 1, Q.rat (-37) 68, Q.rat (1) 29]⟩]⟩,
    ⟨Q.rat (11577) 12800, Q.rat (2951) 3200, [⟨Q.ofNat 1, true, [Q.rat (1) 100, Q.rat (-1) 7, Q.ofNat 1, Q.rat (-23) 43, Q.rat (1) 28]⟩]⟩,
    ⟨Q.rat (2951) 3200, Q.rat (12031) 12800, [⟨Q.rat (86) 639, true, [Q.rat (1) 100, Q.rat (-5) 34, Q.ofNat 1, Q.rat (-8) 15, Q.rat (3) 77]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 100, Q.rat (-13) 87, Q.ofNat 1, Q.rat (-10) 19, Q.rat (1) 27]⟩]⟩,
    ⟨Q.rat (12031) 12800, Q.rat (6129) 6400, [⟨Q.rat (61) 370, true, [Q.ofNat 0, Q.rat (15) 98, Q.ofInt (-1), Q.rat (51) 97, Q.rat (-1) 25]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (13) 83, Q.ofInt (-1), Q.rat (14) 27, Q.rat (-1) 26]⟩]⟩,
    ⟨Q.rat (6129) 6400, Q.rat (24743) 25600, [⟨Q.rat (1687) 765, false, [Q.rat (-12) 19, Q.ofNat 1, Q.rat (-1) 4]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 5, Q.rat (1) 19, Q.ofNat 1, Q.rat (-1) 3]⟩]⟩,
    ⟨Q.rat (24743) 25600, Q.rat (2497) 2560, [⟨Q.rat (2101) 926, false, [Q.rat (-9) 14, Q.ofNat 1, Q.rat (-1) 4]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 27, Q.rat (-2) 97, Q.ofNat 1, Q.rat (-29) 89]⟩]⟩,
    ⟨Q.rat (2497) 2560, Q.rat (25197) 25600, [⟨Q.rat (131) 265, true, [Q.ofNat 0, Q.rat (1) 6, Q.ofInt (-1), Q.rat (17) 33, Q.rat (-2) 47]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (13) 76, Q.ofInt (-1), Q.rat (40) 79, Q.rat (-3) 74]⟩]⟩,
    ⟨Q.rat (25197) 25600, Q.rat (1589) 1600, [⟨Q.rat (364) 907, true, [Q.rat (1) 100, Q.rat (6) 35, Q.ofInt (-1), Q.rat (21) 41, Q.rat (-1) 23]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 100, Q.rat (16) 91, Q.ofInt (-1), Q.rat (50) 99, Q.rat (-4) 97]⟩]⟩,
    ⟨Q.rat (1589) 1600, Q.rat (25651) 25600, [⟨Q.rat (318) 919, true, [Q.rat (1) 100, Q.rat (3) 17, Q.ofInt (-1), Q.rat (26) 51, Q.rat (-3) 68]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 100, Q.rat (2) 11, Q.ofInt (-1), Q.rat (1) 2, Q.rat (-4) 95]⟩]⟩,
    ⟨Q.rat (25651) 25600, Q.rat (12939) 12800, [⟨Q.rat (307) 628, true, [Q.rat (-1) 91, Q.rat (-2) 11, Q.ofNat 1, Q.rat (-35) 69, Q.rat (4) 89]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 91, Q.rat (-3) 16, Q.ofNat 1, Q.rat (-49) 99, Q.rat (2) 47]⟩]⟩,
    ⟨Q.rat (12939) 12800, Q.rat (5221) 5120, [⟨Q.rat (523) 711, true, [Q.rat (-1) 76, Q.rat (-17) 91, Q.ofNat 1, Q.rat (-49) 97, Q.rat (1) 22]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 76, Q.rat (-6) 31, Q.ofNat 1, Q.rat (-44) 89, Q.rat (4) 93]⟩]⟩,
    ⟨Q.rat (5221) 5120, Q.rat (6583) 6400, [⟨Q.rat (393) 811, true, [Q.rat (-1) 66, Q.rat (-17) 88, Q.ofNat 1, Q.rat (-50) 99, Q.rat (2) 43]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 66, Q.rat (-1) 5, Q.ofNat 1, Q.rat (-29) 59, Q.rat (4) 91]⟩]⟩,
    ⟨Q.rat (6583) 6400, Q.rat (52891) 51200, [⟨Q.ofNat 1, true, [Q.rat (-1) 60, Q.rat (-18) 89, Q.ofNat 1, Q.rat (-49) 99, Q.rat (1) 22]⟩]⟩,
    ⟨Q.rat (52891) 51200, Q.rat (26559) 25600, [⟨Q.rat (493) 968, true, [Q.rat (-1) 56, Q.rat (-20) 99, Q.ofNat 1, Q.rat (-1) 2, Q.rat (1) 21]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 56, Q.rat (-4) 19, Q.ofNat 1, Q.rat (-21) 43, Q.rat (3) 67]⟩]⟩,
    ⟨Q.rat (26559) 25600, Q.rat (10669) 10240, [⟨Q.ofNat 1, true, [Q.rat (-1) 53, Q.rat (-4) 19, Q.ofNat 1, Q.rat (-33) 67, Q.rat (3) 65]⟩]⟩,
    ⟨Q.rat (10669) 10240, Q.rat (13393) 12800, [⟨Q.ofNat 1, true, [Q.rat (-1) 51, Q.rat (-20) 93, Q.ofNat 1, Q.rat (-29) 59, Q.rat (2) 43]⟩]⟩,
    ⟨Q.rat (13393) 12800, Q.rat (53799) 51200, [⟨Q.ofNat 1, true, [Q.rat (-1) 48, Q.rat (-16) 73, Q.ofNat 1, Q.rat (-26) 53, Q.rat (3) 64]⟩]⟩,
    ⟨Q.rat (53799) 51200, Q.rat (27013) 25600, [⟨Q.ofNat 1, true, [Q.rat (-15) 691, Q.rat (-183) 817, Q.ofNat 1, Q.rat (-139) 284, Q.rat (31) 655]⟩]⟩,
    ⟨Q.rat (27013) 25600, Q.rat (54253) 51200, [⟨Q.ofNat 1, true, [Q.rat (-1) 44, Q.rat (-21) 92, Q.ofNat 1, Q.rat (-45) 92, Q.rat (1) 21]⟩]⟩,
    ⟨Q.rat (54253) 51200, Q.rat (681) 640, [⟨Q.ofNat 1, true, [Q.rat (-5) 213, Q.rat (-184) 785, Q.ofNat 1, Q.rat (-330) 677, Q.rat (5) 104]⟩]⟩,
    ⟨Q.rat (681) 640, Q.rat (54707) 51200, [⟨Q.ofNat 1, true, [Q.rat (-5) 206, Q.rat (-79) 329, Q.ofNat 1, Q.rat (-18) 37, Q.rat (30) 619]⟩]⟩,
    ⟨Q.rat (54707) 51200, Q.rat (27467) 25600, [⟨Q.ofNat 1, true, [Q.rat (-1) 40, Q.rat (-1759) 7143, Q.ofNat 1, Q.rat (-403) 830, Q.rat (216) 4421]⟩]⟩,
    ⟨Q.rat (27467) 25600, Q.rat (55161) 51200, [⟨Q.rat (484) 447, true, [Q.rat (-1) 39, Q.rat (-1) 4, Q.ofNat 1, Q.rat (-18) 37, Q.rat (4) 81]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 39, Q.rat (-22) 87, Q.ofNat 1, Q.rat (-47) 97, Q.rat (3) 61]⟩]⟩,
    ⟨Q.rat (55161) 51200, Q.rat (110549) 102400, [⟨Q.ofNat 1, true, [Q.rat (-12) 461, Q.rat (-151) 585, Q.ofNat 1, Q.rat (-437) 903, Q.rat (45) 908]⟩]⟩,
    ⟨Q.rat (110549) 102400, Q.rat (13847) 12800, [⟨Q.ofNat 1, true, [Q.rat (-12) 457, Q.rat (-133) 508, Q.ofNat 1, Q.rat (-293) 606, Q.rat (32) 643]⟩]⟩,
    ⟨Q.rat (13847) 12800, Q.rat (111003) 102400, [⟨Q.ofNat 1, true, [Q.rat (-2) 75, Q.rat (-9) 34, Q.ofNat 1, Q.rat (-46) 95, Q.rat (1) 20]⟩]⟩,
    ⟨Q.rat (111003) 102400, Q.rat (11123) 10240, [⟨Q.rat (773) 953, true, [Q.rat (-2) 75, Q.rat (-23) 86, Q.ofNat 1, Q.rat (-16) 33, Q.rat (4) 79]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 75, Q.rat (-24) 89, Q.ofNat 1, Q.rat (-14) 29, Q.rat (1) 20]⟩]⟩,
    ⟨Q.rat (11123) 10240, Q.rat (111457) 102400, [⟨Q.ofNat 1, true, [Q.rat (-2) 75, Q.rat (-23) 84, Q.ofNat 1, Q.rat (-27) 56, Q.rat (5) 99]⟩]⟩,
    ⟨Q.rat (111457) 102400, Q.rat (27921) 25600, [⟨Q.rat (235) 588, true, [Q.rat (-1) 37, Q.rat (-8) 29, Q.ofNat 1, Q.rat (-15) 31, Q.rat (5) 98]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 75, Q.rat (-27) 97, Q.ofNat 1, Q.rat (-40) 83, Q.rat (4) 79]⟩]⟩,
    ⟨Q.rat (27921) 25600, Q.rat (111911) 102400, [⟨Q.rat (5) 11, true, [Q.rat (-1) 20, Q.rat (-5) 18, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 19]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (-2) 7, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 20]⟩]⟩,
    ⟨Q.rat (111911) 102400, Q.rat (56069) 51200, [⟨Q.rat (569) 896, true, [Q.rat (-1) 20, Q.rat (-2) 7, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 19]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (-2) 7, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 20]⟩]⟩,
    ⟨Q.rat (56069) 51200, Q.rat (22473) 20480, [⟨Q.rat (591) 650, true, [Q.rat (-1) 20, Q.rat (-2) 7, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 19]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (-5) 17, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 20]⟩]⟩,
    ⟨Q.rat (22473) 20480, Q.rat (7037) 6400, [⟨Q.rat (313) 848, true, [Q.rat (-2) 75, Q.rat (-28) 95, Q.ofNat 1, Q.rat (-14) 29, Q.rat (5) 96]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 38, Q.rat (-14) 47, Q.ofNat 1, Q.rat (-12) 25, Q.rat (5) 97]⟩]⟩,
    ⟨Q.rat (7037) 6400, Q.rat (112819) 102400, [⟨Q.ofNat 1, true, [Q.rat (-1) 38, Q.rat (-16) 53, Q.ofNat 1, Q.rat (-25) 52, Q.rat (4) 77]⟩]⟩,
    ⟨Q.rat (112819) 102400, Q.rat (56523) 51200, [⟨Q.rat (177) 320, true, [Q.rat (-2) 77, Q.rat (-11) 36, Q.ofNat 1, Q.rat (-40) 83, Q.rat (1) 19]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 39, Q.rat (-30) 97, Q.ofNat 1, Q.rat (-23) 48, Q.rat (4) 77]⟩]⟩,
    ⟨Q.rat (56523) 51200, Q.rat (113273) 102400, [⟨Q.rat (1780) 977, true, [Q.rat (-1) 39, Q.rat (-19) 61, Q.ofNat 1, Q.rat (-13) 27, Q.rat (1) 19]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 40, Q.rat (-29) 92, Q.ofNat 1, Q.rat (-45) 94, Q.rat (5) 96]⟩]⟩,
    ⟨Q.rat (113273) 102400, Q.rat (1135) 1024, [⟨Q.rat (523) 864, true, [Q.rat (-1) 20, Q.rat (-6) 19, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 19]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-6) 19, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 19]⟩]⟩,
    ⟨Q.rat (1135) 1024, Q.rat (227227) 204800, [⟨Q.rat (715) 993, true, [Q.rat (-1) 41, Q.rat (-10) 31, Q.ofNat 1, Q.rat (-38) 79, Q.rat (4) 75]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 83, Q.rat (-18) 55, Q.ofNat 1, Q.rat (-11) 23, Q.rat (1) 19]⟩]⟩,
    ⟨Q.rat (227227) 204800, Q.rat (113727) 102400, [⟨Q.rat (803) 992, true, [Q.rat (-2) 83, Q.rat (-29) 89, Q.ofNat 1, Q.rat (-38) 79, Q.rat (3) 56]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 85, Q.rat (-33) 100, Q.ofNat 1, Q.rat (-43) 90, Q.rat (1) 19]⟩]⟩,
    ⟨Q.rat (113727) 102400, Q.rat (227681) 204800, [⟨Q.ofNat 1, true, [Q.rat (-1) 43, Q.rat (-1) 3, Q.ofNat 1, Q.rat (-23) 48, Q.rat (5) 94]⟩]⟩,
    ⟨Q.rat (227681) 204800, Q.rat (56977) 51200, [⟨Q.ofNat 1, true, [Q.rat (-2) 87, Q.rat (-33) 98, Q.ofNat 1, Q.rat (-23) 48, Q.rat (4) 75]⟩]⟩,
    ⟨Q.rat (56977) 51200, Q.rat (45627) 40960, [⟨Q.ofNat 1, true, [Q.rat (-3) 134, Q.rat (-107) 315, Q.ofNat 1, Q.rat (-327) 683, Q.rat (16) 299]⟩]⟩,
    ⟨Q.rat (45627) 40960, Q.rat (114181) 102400, [⟨Q.ofNat 1, true, [Q.rat (-124) 5683, Q.rat (-2827) 8227, Q.ofNat 1, Q.rat (-1778) 3715, Q.rat (499) 9300]⟩]⟩,
    ⟨Q.rat (114181) 102400, Q.rat (228589) 204800, [⟨Q.ofNat 1, true, [Q.rat (-19) 896, Q.rat (-347) 998, Q.ofNat 1, Q.rat (-122) 255, Q.rat (46) 855]⟩]⟩,
    ⟨Q.rat (228589) 204800, Q.rat (14301) 12800, [⟨Q.ofNat 1, true, [Q.rat (-19) 925, Q.rat (-259) 736, Q.ofNat 1, Q.rat (-11) 23, Q.rat (28) 519]⟩]⟩,
    ⟨Q.rat (14301) 12800, Q.rat (229043) 204800, [⟨Q.ofNat 1, true, [Q.rat (-9) 454, Q.rat (-57) 160, Q.ofNat 1, Q.rat (-371) 776, Q.rat (31) 573]⟩]⟩,
    ⟨Q.rat (229043) 204800, Q.rat (22927) 20480, [⟨Q.ofNat 1, true, [Q.rat (-2) 105, Q.rat (-307) 851, Q.ofNat 1, Q.rat (-433) 906, Q.rat (51) 940]⟩]⟩,
    ⟨Q.rat (22927) 20480, Q.rat (229497) 204800, [⟨Q.ofNat 1, true, [Q.rat (-14) 769, Q.rat (-224) 613, Q.ofNat 1, Q.rat (-247) 517, Q.rat (37) 680]⟩]⟩,
    ⟨Q.rat (229497) 204800, Q.rat (57431) 51200, [⟨Q.rat (59) 745, true, [Q.rat (-13) 746, Q.rat (-351) 950, Q.ofNat 1, Q.rat (-185) 387, Q.rat (17) 311]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 289, Q.rat (-224) 605, Q.ofNat 1, Q.rat (-341) 714, Q.rat (40) 733]⟩]⟩,
    ⟨Q.rat (57431) 51200, Q.rat (229951) 204800, [⟨Q.rat (88) 713, true, [Q.rat (-4) 243, Q.rat (-249) 665, Q.ofNat 1, Q.rat (-335) 701, Q.rat (46) 839]⟩, ⟨Q.ofNat 1, true, [Q.rat (-4) 245, Q.rat (-367) 978, Q.ofNat 1, Q.rat (-423) 886, Q.rat (37) 676]⟩]⟩,
    ⟨Q.rat (229951) 204800, Q.rat (460129) 409600, [⟨Q.ofNat 1, true, [Q.rat (-3) 193, Q.rat (-378) 997, Q.ofNat 1, Q.rat (-347) 727, Q.rat (48) 875]⟩]⟩,
    ⟨Q.rat (460129) 409600, Q.rat (115089) 102400, [⟨Q.ofNat 1, true, [Q.rat (-1) 66, Q.rat (-37) 97, Q.ofNat 1, Q.rat (-21) 44, Q.rat (5) 91]⟩]⟩,
    ⟨Q.rat (115089) 102400, Q.rat (460583) 409600, [⟨Q.rat (215) 846, true, [Q.rat (-13) 891, Q.rat (-369) 962, Q.ofNat 1, Q.rat (-267) 559, Q.rat (43) 780]⟩, ⟨Q.ofNat 1, true, [Q.rat (-7) 485, Q.rat (-228) 593, Q.ofNat 1, Q.rat (-407) 853, Q.rat (52) 945]⟩]⟩,
    ⟨Q.rat (460583) 409600, Q.rat (46081) 40960, [⟨Q.rat (279) 917, true, [Q.rat (-11) 785, Q.rat (-124) 321, Q.ofNat 1, Q.rat (-330) 691, Q.rat (9) 163]⟩, ⟨Q.ofNat 1, true, [Q.rat (-9) 650, Q.rat (-352) 909, Q.ofNat 1, Q.rat (-447) 937, Q.rat (55) 998]⟩]⟩,
    ⟨Q.rat (46081) 40960, Q.rat (461037) 409600, [⟨Q.rat (617) 761, true, [Q.rat (-1) 75, Q.rat (-37) 95, Q.ofNat 1, Q.rat (-21) 44, Q.rat (1) 18]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 75, Q.rat (-30) 77, Q.ofNat 1, Q.rat (-21) 44, Q.rat (5) 91]⟩]⟩,
    ⟨Q.rat (461037) 409600, Q.rat (28829) 25600, [⟨Q.rat (271) 868, true, [Q.rat (-5) 391, Q.rat (-29) 74, Q.ofNat 1, Q.rat (-349) 731, Q.rat (19) 343]⟩, ⟨Q.ofNat 1, true, [Q.rat (-10) 793, Q.rat (-277) 705, Q.ofNat 1, Q.rat (-258) 541, Q.rat (23) 416]⟩]⟩,
    ⟨Q.rat (28829) 25600, Q.rat (461491) 409600, [⟨Q.rat (64) 175, true, [Q.rat (-11) 906, Q.rat (-242) 613, Q.ofNat 1, Q.rat (-369) 773, Q.rat (44) 793]⟩, ⟨Q.ofNat 1, true, [Q.rat (-3) 251, Q.rat (-19) 48, Q.ofNat 1, Q.rat (-401) 841, Q.rat (17) 307]⟩]⟩,
    ⟨Q.rat (461491) 409600, Q.rat (230859) 204800, [⟨Q.ofNat 1, true, [Q.rat (-11) 967, Q.rat (-321) 806, Q.ofNat 1, Q.rat (-83) 174, Q.rat (55) 991]⟩]⟩,
    ⟨Q.rat (230859) 204800, Q.rat (92389) 81920, [⟨Q.rat (379) 920, true, [Q.rat (-9) 835, Q.rat (-335) 836, Q.ofNat 1, Q.rat (-241) 505, Q.rat (53) 952]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 473, Q.rat (-391) 973, Q.ofNat 1, Q.rat (-296) 621, Q.rat (1) 18]⟩]⟩,
    ⟨Q.rat (92389) 81920, Q.rat (115543) 102400, [⟨Q.rat (369) 869, true, [Q.rat (-7) 696, Q.rat (-235) 582, Q.ofNat 1, Q.rat (-397) 832, Q.rat (44) 789]⟩, ⟨Q.ofNat 1, true, [Q.rat (-8) 813, Q.rat (-49) 121, Q.ofNat 1, Q.rat (-417) 875, Q.rat (33) 593]⟩]⟩,
    ⟨Q.rat (115543) 102400, Q.rat (462399) 409600, [⟨Q.rat (390) 869, true, [Q.rat (-8) 859, Q.rat (-389) 956, Q.ofNat 1, Q.rat (-125) 262, Q.rat (10) 179]⟩, ⟨Q.ofNat 1, true, [Q.rat (-9) 991, Q.rat (-211) 517, Q.ofNat 1, Q.rat (-385) 808, Q.rat (50) 897]⟩]⟩,
    ⟨Q.rat (462399) 409600, Q.rat (231313) 204800, [⟨Q.rat (486) 505, true, [Q.rat (-1) 100, Q.rat (-41) 100, Q.ofNat 1, Q.rat (-31) 65, Q.rat (5) 89]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 100, Q.rat (-37) 90, Q.ofNat 1, Q.rat (-10) 21, Q.rat (1) 18]⟩]⟩,
    ⟨Q.rat (231313) 204800, Q.rat (462853) 409600, [⟨Q.rat (377) 744, true, [Q.rat (-5) 646, Q.rat (-384) 929, Q.ofNat 1, Q.rat (-145) 304, Q.rat (37) 660]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 668, Q.rat (-260) 627, Q.ofNat 1, Q.rat (-171) 359, Q.rat (33) 590]⟩]⟩,
    ⟨Q.rat (462853) 409600, Q.rat (11577) 10240, [⟨Q.rat (546) 967, true, [Q.rat (-4) 579, Q.rat (-5) 12, Q.ofNat 1, Q.rat (-475) 996, Q.rat (31) 552]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 753, Q.rat (-301) 720, Q.ofNat 1, Q.rat (-451) 947, Q.rat (33) 589]⟩]⟩,
    ⟨Q.rat (11577) 10240, Q.rat (463307) 409600, [⟨Q.rat (170) 273, true, [Q.rat (-3) 496, Q.rat (-289) 688, Q.ofNat 1, Q.rat (-103) 216, Q.rat (31) 551]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 347, Q.rat (-145) 344, Q.ofNat 1, Q.rat (-469) 985, Q.rat (11) 196]⟩]⟩,
    ⟨Q.rat (463307) 409600, Q.rat (926841) 819200, [⟨Q.rat (119) 236, true, [Q.rat (-1) 100, Q.rat (-41) 97, Q.ofNat 1, Q.rat (-41) 86, Q.rat (4) 71]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 100, Q.rat (-14) 33, Q.ofNat 1, Q.rat (-10) 21, Q.rat (5) 89]⟩]⟩,
    ⟨Q.rat (926841) 819200, Q.rat (231767) 204800, [⟨Q.rat (5472) 799, true, [Q.ofNat 0, Q.rat (-14) 33, Q.ofNat 1, Q.rat (-41) 86, Q.rat (4) 71]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-23) 54, Q.ofNat 1, Q.rat (-10) 21, Q.rat (5) 89]⟩]⟩,
    ⟨Q.rat (231767) 204800, Q.rat (185459) 163840, [⟨Q.rat (141) 215, true, [Q.rat (-4) 895, Q.rat (-127) 298, Q.ofNat 1, Q.rat (-441) 925, Q.rat (53) 939]⟩, ⟨Q.ofNat 1, true, [Q.rat (-4) 963, Q.rat (-373) 872, Q.ofNat 1, Q.rat (-377) 792, Q.rat (21) 373]⟩]⟩,
    ⟨Q.rat (185459) 163840, Q.rat (463761) 409600, [⟨Q.rat (488) 823, true, [Q.ofNat 0, Q.rat (-3) 7, Q.ofNat 1, Q.rat (-41) 86, Q.rat (3) 53]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-43) 100, Q.ofNat 1, Q.rat (-10) 21, Q.rat (4) 71]⟩]⟩,
    ⟨Q.rat (463761) 409600, Q.rat (927749) 819200, [⟨Q.rat (245) 229, true, [Q.ofNat 0, Q.rat (-31) 72, Q.ofNat 1, Q.rat (-10) 21, Q.rat (3) 53]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-28) 65, Q.ofNat 1, Q.rat (-10) 21, Q.rat (4) 71]⟩]⟩,
    ⟨Q.rat (927749) 819200, Q.rat (115997) 102400, [⟨Q.rat (903) 401, true, [Q.ofNat 0, Q.rat (-41) 95, Q.ofNat 1, Q.rat (-41) 86, Q.rat (3) 53]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-13) 30, Q.ofNat 1, Q.rat (-39) 82, Q.rat (4) 71]⟩]⟩,
    ⟨Q.rat (115997) 102400, Q.rat (928203) 819200, [⟨Q.ofNat 1, true, [Q.rat (-2) 855, Q.rat (-202) 465, Q.ofNat 1, Q.rat (-10) 21, Q.rat (34) 601]⟩]⟩,
    ⟨Q.rat (928203) 819200, Q.rat (92843) 81920, [⟨Q.rat (142) 967, true, [Q.ofNat 0, Q.rat (-37) 85, Q.ofNat 1, Q.rat (-41) 86, Q.rat (5) 88]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-38) 87, Q.ofNat 1, Q.rat (-39) 82, Q.rat (3) 53]⟩]⟩,
    ⟨Q.rat (92843) 81920, Q.rat (928657) 819200, [⟨Q.rat (131) 214, true, [Q.ofNat 0, Q.rat (-7) 16, Q.ofNat 1, Q.rat (-41) 86, Q.rat (5) 88]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-18) 41, Q.ofNat 1, Q.rat (-39) 82, Q.rat (3) 53]⟩]⟩,
    ⟨Q.rat (928657) 819200, Q.rat (232221) 204800, [⟨Q.rat (971) 677, true, [Q.ofNat 0, Q.rat (-18) 41, Q.ofNat 1, Q.rat (-41) 86, Q.rat (5) 88]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-41) 93, Q.ofNat 1, Q.rat (-39) 82, Q.rat (3) 53]⟩]⟩,
    ⟨Q.rat (232221) 204800, Q.rat (929111) 819200, [⟨Q.rat (289) 368, true, [Q.ofNat 0, Q.rat (-389) 882, Q.ofNat 1, Q.rat (-325) 682, Q.rat (50) 879]⟩, ⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-373) 842, Q.ofNat 1, Q.rat (-391) 822, Q.rat (49) 864]⟩]⟩,
    ⟨Q.rat (929111) 819200, Q.rat (464669) 409600, [⟨Q.ofNat 1, true, [Q.rat (1) 3223, Q.rat (-2602) 5859, Q.ofNat 1, Q.rat (-4567) 9594, Q.rat (76) 1337]⟩]⟩,
    ⟨Q.rat (464669) 409600, Q.rat (185913) 163840, [⟨Q.ofNat 1, true, [Q.rat (1) 1000, Q.rat (-327) 733, Q.ofNat 1, Q.rat (-228) 479, Q.rat (40) 703]⟩]⟩,
    ⟨Q.rat (185913) 163840, Q.rat (227) 200, [⟨Q.ofNat 1, true, [Q.rat (1) 695, Q.rat (-229) 511, Q.ofNat 1, Q.rat (-386) 811, Q.rat (52) 913]⟩]⟩
  ]

def cert_AHO_g_1 : QMCertQ where
  mu := Q.ofNat 1
  g := Q.ofNat 1
  hg := by decide
  e_tail := Q.ofNat 0
  e_lb := Q.rat (277) 200
  k_max := 6
  subintervals := [
    ⟨Q.ofNat 0, Q.rat (277) 400, [⟨Q.rat (107) 472, true, [Q.rat (-1) 20, Q.rat (7) 10, Q.ofInt (-1), Q.rat (3) 16]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 15, Q.ofNat 1, Q.rat (-17) 20, Q.ofNat 0]⟩]⟩,
    ⟨Q.rat (277) 400, Q.rat (277) 320, [⟨Q.ofNat 1, true, [Q.rat (-2) 17, Q.ofNat 1, Q.rat (-11) 12, Q.rat (1) 8]⟩]⟩,
    ⟨Q.rat (277) 320, Q.rat (831) 800, [⟨Q.rat (377) 816, true, [Q.rat (-1) 16, Q.rat (4) 5, Q.ofInt (-1), Q.rat (4) 17]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 8, Q.ofNat 1, Q.rat (-10) 11, Q.rat (1) 7]⟩]⟩,
    ⟨Q.rat (831) 800, Q.rat (3601) 3200, [⟨Q.ofNat 1, true, [Q.rat (-2) 19, Q.rat (19) 20, Q.ofInt (-1), Q.rat (4) 19]⟩]⟩,
    ⟨Q.rat (3601) 3200, Q.rat (7479) 6400, [⟨Q.ofNat 1, true, [Q.rat (-1) 10, Q.rat (14) 15, Q.ofInt (-1), Q.rat (2) 9]⟩]⟩,
    ⟨Q.rat (7479) 6400, Q.rat (1939) 1600, [⟨Q.rat (305) 692, true, [Q.rat (-1) 12, Q.rat (7) 8, Q.ofInt (-1), Q.rat (4) 17]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 10, Q.rat (12) 13, Q.ofInt (-1), Q.rat (2) 9]⟩]⟩,
    ⟨Q.rat (1939) 1600, Q.rat (8033) 6400, [⟨Q.rat (663) 932, true, [Q.rat (-1) 12, Q.rat (6) 7, Q.ofInt (-1), Q.rat (4) 17]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 10, Q.rat (10) 11, Q.ofInt (-1), Q.rat (3) 13]⟩]⟩,
    ⟨Q.rat (8033) 6400, Q.rat (16343) 12800, [⟨Q.rat (1474388825440107541501107523) 907541501107523000000000000, true, [Q.rat (-1) 11, Q.rat (13) 15, Q.ofInt (-1), Q.rat (4) 17]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 11, Q.rat (7) 8, Q.ofInt (-1), Q.rat (4) 17]⟩]⟩,
    ⟨Q.rat (16343) 12800, Q.rat (831) 640, [⟨Q.rat (340) 581, true, [Q.rat (-1) 12, Q.rat (13) 15, Q.ofInt (-1), Q.rat (1) 4]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 11, Q.rat (13) 15, Q.ofInt (-1), Q.rat (4) 17]⟩]⟩,
    ⟨Q.rat (831) 640, Q.rat (33517) 25600, [⟨Q.ofNat 1, true, [Q.rat (-7) 81, Q.rat (19) 22, Q.ofInt (-1), Q.rat (11) 45]⟩]⟩,
    ⟨Q.rat (33517) 25600, Q.rat (16897) 12800, [⟨Q.ofNat 1, true, [Q.rat (-3) 35, Q.rat (49) 57, Q.ofInt (-1), Q.rat (14) 57]⟩]⟩,
    ⟨Q.rat (16897) 12800, Q.rat (34071) 25600, [⟨Q.rat (188) 821, true, [Q.rat (-1) 12, Q.rat (73) 86, Q.ofInt (-1), Q.rat (24) 97]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 59, Q.rat (83) 97, Q.ofInt (-1), Q.rat (20) 81]⟩]⟩,
    ⟨Q.rat (34071) 25600, Q.rat (8587) 6400, [⟨Q.rat (174) 653, false, [Q.rat (-7) 67, Q.rat (11) 38, Q.rat (86) 97, Q.ofInt (-1), Q.rat (1) 5]⟩, ⟨Q.ofNat 1, false, [Q.rat (-5) 47, Q.rat (11) 40, Q.rat (48) 53, Q.ofInt (-1), Q.rat (19) 96]⟩]⟩,
    ⟨Q.rat (8587) 6400, Q.rat (68973) 51200, [⟨Q.rat (119) 412, true, [Q.rat (41) 423, Q.rat (-587) 659, Q.ofNat 1, Q.rat (-147) 583, Q.rat (4) 905]⟩, ⟨Q.ofNat 1, true, [Q.rat (7) 72, Q.rat (-58) 65, Q.ofNat 1, Q.rat (-58) 231, Q.rat (4) 965]⟩]⟩,
    ⟨Q.rat (68973) 51200, Q.rat (1385) 1024, [⟨Q.rat (339) 512, false, [Q.rat (-6) 37, Q.rat (31) 80, Q.rat (29) 33, Q.ofInt (-1), Q.rat (19) 96]⟩, ⟨Q.ofNat 1, false, [Q.rat (-8) 49, Q.rat (35) 96, Q.rat (85) 94, Q.ofInt (-1), Q.rat (11) 56]⟩]⟩,
    ⟨Q.rat (1385) 1024, Q.rat (69527) 51200, [⟨Q.rat (674) 995, false, [Q.rat (-1) 5, Q.rat (4) 9, Q.rat (85) 97, Q.ofInt (-1), Q.rat (15) 76]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 5, Q.rat (39) 94, Q.rat (67) 74, Q.ofInt (-1), Q.rat (17) 87]⟩]⟩,
    ⟨Q.rat (69527) 51200, Q.rat (139331) 102400, [⟨Q.ofNat 1, false, [Q.rat (-22) 93, Q.rat (21) 44, Q.rat (83) 93, Q.ofInt (-1), Q.rat (8) 41]⟩]⟩,
    ⟨Q.rat (139331) 102400, Q.rat (17451) 12800, [⟨Q.ofNat 1, false, [Q.rat (-261) 980, Q.rat (214) 415, Q.rat (343) 384, Q.ofInt (-1), Q.rat (163) 839]⟩]⟩,
    ⟨Q.rat (17451) 12800, Q.rat (27977) 20480, [⟨Q.ofNat 1, false, [Q.rat (-25) 83, Q.rat (52) 93, Q.rat (17) 19, Q.ofInt (-1), Q.rat (17) 88]⟩]⟩,
    ⟨Q.rat (27977) 20480, Q.rat (70081) 51200, [⟨Q.rat (19) 108, false, [Q.rat (-23) 67, Q.rat (8) 13, Q.rat (74) 83, Q.ofInt (-1), Q.rat (5) 26]⟩, ⟨Q.ofNat 1, false, [Q.rat (-13) 38, Q.rat (14) 23, Q.rat (26) 29, Q.ofInt (-1), Q.rat (19) 99]⟩]⟩,
    ⟨Q.rat (70081) 51200, Q.rat (280601) 204800, [⟨Q.rat (44) 67, false, [Q.rat (-36) 95, Q.rat (25) 38, Q.rat (25) 28, Q.ofInt (-1), Q.rat (17) 89]⟩, ⟨Q.ofNat 1, false, [Q.rat (-20) 53, Q.rat (13) 20, Q.rat (53) 59, Q.ofInt (-1), Q.rat (4) 21]⟩]⟩,
    ⟨Q.rat (280601) 204800, Q.rat (140439) 102400, [⟨Q.rat (544) 915, false, [Q.rat (32) 79, Q.rat (-31) 45, Q.rat (-59) 66, Q.ofNat 1, Q.rat (-19) 100]⟩, ⟨Q.ofNat 1, false, [Q.rat (25) 62, Q.rat (-17) 25, Q.rat (-9) 10, Q.ofNat 1, Q.rat (-15) 79]⟩]⟩,
    ⟨Q.rat (140439) 102400, Q.rat (56231) 40960, [⟨Q.rat (587) 858, false, [Q.rat (-36) 83, Q.rat (13) 18, Q.rat (77) 86, Q.ofInt (-1), Q.rat (7) 37]⟩, ⟨Q.ofNat 1, false, [Q.rat (-22) 51, Q.rat (47) 66, Q.rat (46) 51, Q.ofInt (-1), Q.rat (17) 90]⟩]⟩,
    ⟨Q.rat (56231) 40960, Q.rat (35179) 25600, [⟨Q.rat (413) 762, false, [Q.rat (-7) 15, Q.rat (13) 17, Q.rat (17) 19, Q.ofInt (-1), Q.rat (3) 16]⟩, ⟨Q.ofNat 1, false, [Q.rat (-6) 13, Q.rat (3) 4, Q.rat (9) 10, Q.ofInt (-1), Q.rat (3) 16]⟩]⟩,
    ⟨Q.rat (35179) 25600, Q.rat (281709) 204800, [⟨Q.rat (255) 547, false, [Q.rat (-1) 2, Q.rat (4) 5, Q.rat (9) 10, Q.ofInt (-1), Q.rat (3) 16]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 2, Q.rat (7) 9, Q.rat (10) 11, Q.ofInt (-1), Q.rat (3) 16]⟩]⟩,
    ⟨Q.rat (281709) 204800, Q.rat (140993) 102400, [⟨Q.rat (1081) 991, true, [Q.rat (-1) 83, Q.rat (-27) 100, Q.ofNat 1, Q.rat (-69) 98, Q.rat (1) 8, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-19) 80, Q.rat (7) 72, Q.ofNat 1, Q.rat (-62) 81, Q.rat (9) 70]⟩]⟩,
    ⟨Q.rat (140993) 102400, Q.rat (564249) 409600, [⟨Q.rat (145) 699, false, [Q.rat (-556) 995, Q.rat (238) 277, Q.rat (632) 697, Q.ofInt (-1), Q.rat (57) 308]⟩, ⟨Q.ofNat 1, false, [Q.rat (-24) 43, Q.rat (6) 7, Q.rat (878) 967, Q.ofInt (-1), Q.rat (79) 427]⟩]⟩,
    ⟨Q.rat (564249) 409600, Q.rat (282263) 204800, [⟨Q.rat (236) 405, true, [Q.ofNat 0, Q.rat (-9) 20, Q.ofNat 1, Q.rat (-9) 16, Q.rat (1) 12, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-7) 13, Q.rat (13) 17, Q.ofNat 1, Q.ofInt (-1), Q.rat (2) 11]⟩]⟩,
    ⟨Q.rat (282263) 204800, Q.rat (564803) 409600, [⟨Q.rat (704) 643, true, [Q.ofNat 0, Q.rat (-9) 19, Q.ofNat 1, Q.rat (-6) 11, Q.rat (1) 13, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-5) 11, Q.rat (6) 11, Q.ofNat 1, Q.rat (-13) 14, Q.rat (1) 6]⟩]⟩,
    ⟨Q.rat (564803) 409600, Q.rat (14127) 10240, [⟨Q.rat (1245) 784, true, [Q.rat (1) 20, Q.rat (-1) 2, Q.ofNat 1, Q.rat (-10) 19, Q.rat (1) 14, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-3) 8, Q.rat (4) 11, Q.ofNat 1, Q.rat (-17) 20, Q.rat (3) 20]⟩]⟩,
    ⟨Q.rat (14127) 10240, Q.rat (565357) 409600, [⟨Q.rat (1483) 727, true, [Q.rat (3) 97, Q.rat (-37) 72, Q.ofNat 1, Q.rat (-37) 72, Q.rat (4) 61, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-16) 51, Q.rat (11) 52, Q.ofNat 1, Q.rat (-64) 81, Q.rat (2) 15]⟩]⟩,
    ⟨Q.rat (565357) 409600, Q.rat (282817) 204800, [⟨Q.rat (1955) 848, true, [Q.rat (3) 89, Q.rat (-37) 70, Q.ofNat 1, Q.rat (-50) 99, Q.rat (1) 16, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-23) 89, Q.rat (4) 47, Q.ofNat 1, Q.rat (-37) 50, Q.rat (11) 90]⟩]⟩,
    ⟨Q.rat (282817) 204800, Q.rat (565911) 409600, [⟨Q.rat (277) 112, true, [Q.rat (11) 305, Q.rat (-431) 797, Q.ofNat 1, Q.rat (-257) 519, Q.rat (3) 50, Q.rat (1) 454]⟩, ⟨Q.ofNat 1, false, [Q.rat (-184) 877, Q.rat (-24) 985, Q.ofNat 1, Q.rat (-601) 862, Q.rat (57) 505]⟩]⟩,
    ⟨Q.rat (565911) 409600, Q.rat (141547) 102400, [⟨Q.rat (2484) 947, true, [Q.rat (23) 604, Q.rat (-167) 303, Q.ofNat 1, Q.rat (-257) 526, Q.rat (43) 737, Q.rat (1) 452]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 6, Q.rat (-86) 713, Q.ofNat 1, Q.rat (-101) 153, Q.rat (82) 783]⟩]⟩,
    ⟨Q.rat (141547) 102400, Q.rat (113293) 81920, [⟨Q.rat (2667) 979, true, [Q.rat (26) 653, Q.rat (-505) 902, Q.ofNat 1, Q.rat (-385) 796, Q.rat (54) 941, Q.rat (2) 929]⟩, ⟨Q.ofNat 1, false, [Q.rat (-23) 180, Q.rat (-192) 929, Q.ofNat 1, Q.rat (-463) 738, Q.rat (4) 41]⟩]⟩,
    ⟨Q.rat (113293) 81920, Q.rat (283371) 204800, [⟨Q.rat (2683) 965, true, [Q.rat (14) 339, Q.rat (-203) 358, Q.ofNat 1, Q.rat (-208) 433, Q.rat (2) 35, Q.rat (2) 993]⟩, ⟨Q.ofNat 1, false, [Q.rat (-89) 965, Q.rat (-150) 527, Q.ofNat 1, Q.rat (-241) 403, Q.rat (67) 735]⟩]⟩,
    ⟨Q.rat (283371) 204800, Q.rat (1133761) 819200, [⟨Q.rat (271) 97, true, [Q.rat (3) 71, Q.rat (-4) 7, Q.ofNat 1, Q.rat (-433) 904, Q.rat (32) 557, Q.rat (1) 539]⟩, ⟨Q.ofNat 1, false, [Q.rat (-37) 549, Q.rat (-21) 62, Q.ofNat 1, Q.rat (-516) 893, Q.rat (40) 461]⟩]⟩,
    ⟨Q.rat (1133761) 819200, Q.rat (567019) 409600, [⟨Q.rat (1633) 570, true, [Q.rat (1) 20, Q.rat (-4) 7, Q.ofNat 1, Q.rat (-9) 19, Q.rat (1) 17, Q.ofNat 0]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 19, Q.rat (-3) 8, Q.ofNat 1, Q.rat (-9) 16, Q.rat (1) 12]⟩]⟩,
    ⟨Q.rat (567019) 409600, Q.rat (226863) 163840, [⟨Q.rat (2509) 904, true, [Q.rat (37) 854, Q.rat (-72) 125, Q.ofNat 1, Q.rat (-269) 562, Q.rat (14) 239, Q.rat (1) 639]⟩, ⟨Q.ofNat 1, false, [Q.rat (-35) 963, Q.rat (-315) 776, Q.ofNat 1, Q.rat (-47) 85, Q.rat (38) 467]⟩]⟩,
    ⟨Q.rat (226863) 163840, Q.rat (277) 200, [⟨Q.rat (553) 201, true, [Q.rat (33) 754, Q.rat (-539) 933, Q.ofNat 1, Q.rat (-23) 48, Q.rat (27) 454, Q.rat (1) 725]⟩, ⟨Q.ofNat 1, false, [Q.rat (-13) 602, Q.rat (-418) 955, Q.ofNat 1, Q.rat (-164) 303, Q.rat (60) 761]⟩]⟩
  ]

def cert_AHO_g_10 : QMCertQ where
  mu := Q.ofNat 1
  g := Q.ofNat 10
  hg := by decide
  e_tail := Q.ofNat 0
  e_lb := Q.rat (231) 100
  k_max := 5
  subintervals := [
    ⟨Q.ofNat 0, Q.rat (231) 200, [⟨Q.rat (373) 491, true, [Q.ofNat 0, Q.rat (-5) 7, Q.ofNat 1]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 11, Q.ofInt (-1), Q.rat (3) 4]⟩]⟩,
    ⟨Q.rat (231) 200, Q.rat (231) 160, [⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (-14) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (231) 160, Q.rat (693) 400, [⟨Q.rat (916) 689, true, [Q.rat (-1) 20, Q.rat (9) 14, Q.ofInt (-1), Q.rat (5) 17]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 13, Q.rat (-11) 12, Q.ofNat 1, Q.rat (-1) 12]⟩]⟩,
    ⟨Q.rat (693) 400, Q.rat (3003) 1600, [⟨Q.ofNat 1, true, [Q.rat (-1) 18, Q.rat (3) 4, Q.ofInt (-1), Q.rat (2) 9]⟩]⟩,
    ⟨Q.rat (3003) 1600, Q.rat (1617) 800, [⟨Q.rat (88716636864500712522979885977) 7152657257229727000000000000, true, [Q.rat (1) 20, Q.rat (-7) 13, Q.ofNat 1, Q.rat (-3) 16, Q.rat (-1) 6]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (-9) 16, Q.ofNat 1, Q.rat (-2) 15, Q.rat (-3) 16]⟩]⟩,
    ⟨Q.rat (1617) 800, Q.rat (6699) 3200, [⟨Q.rat (518) 935, true, [Q.rat (-1) 19, Q.rat (13) 19, Q.ofInt (-1), Q.rat (5) 17]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 17, Q.rat (5) 7, Q.ofInt (-1), Q.rat (5) 19]⟩]⟩,
    ⟨Q.rat (6699) 3200, Q.rat (693) 320, [⟨Q.ofNat 1, true, [Q.rat (3) 94, Q.rat (-24) 43, Q.ofNat 1, Q.rat (-4) 21, Q.rat (-3) 20]⟩]⟩,
    ⟨Q.rat (693) 320, Q.rat (14091) 6400, [⟨Q.ofNat 1, true, [Q.rat (1) 30, Q.rat (-51) 91, Q.ofNat 1, Q.rat (-1) 5, Q.rat (-10) 71]⟩]⟩,
    ⟨Q.rat (14091) 6400, Q.rat (7161) 3200, [⟨Q.rat (6) 13, true, [Q.rat (3) 89, Q.rat (-54) 97, Q.ofNat 1, Q.rat (-2) 9, Q.rat (-6) 47]⟩, ⟨Q.ofNat 1, true, [Q.rat (1) 29, Q.rat (-50) 89, Q.ofNat 1, Q.rat (-17) 82, Q.rat (-5) 37]⟩]⟩,
    ⟨Q.rat (7161) 3200, Q.rat (1155) 512, [⟨Q.rat (1527) 44, true, [Q.rat (1) 29, Q.rat (-44) 79, Q.ofNat 1, Q.rat (-19) 83, Q.rat (-11) 90]⟩, ⟨Q.ofNat 1, false, [Q.rat (1) 100, Q.rat (36) 95, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (1155) 512, Q.rat (14553) 6400, [⟨Q.rat (945) 148, true, [Q.rat (3) 91, Q.rat (-7) 13, Q.ofNat 1, Q.rat (-9) 32, Q.rat (-5) 53]⟩, ⟨Q.ofNat 1, false, [Q.ofNat 0, Q.rat (2) 5, Q.ofInt (-1), Q.rat (28) 57]⟩]⟩,
    ⟨Q.rat (14553) 6400, Q.rat (58443) 25600, [⟨Q.rat (3960) 989, true, [Q.rat (-2) 63, Q.rat (43) 82, Q.ofInt (-1), Q.rat (19) 59, Q.rat (5) 69]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 100, Q.rat (28) 67, Q.ofInt (-1), Q.rat (15) 31]⟩]⟩,
    ⟨Q.rat (58443) 25600, Q.rat (29337) 12800, [⟨Q.rat (835) 258, true, [Q.rat (3) 97, Q.rat (-35) 68, Q.ofNat 1, Q.rat (-7) 20, Q.rat (-3) 52]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 91, Q.rat (40) 93, Q.ofInt (-1), Q.rat (45) 94]⟩]⟩,
    ⟨Q.rat (29337) 12800, Q.rat (11781) 5120, [⟨Q.rat (2483) 915, true, [Q.rat (3) 100, Q.rat (-50) 99, Q.ofNat 1, Q.rat (-36) 95, Q.rat (-3) 71]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 64, Q.rat (31) 70, Q.ofInt (-1), Q.rat (44) 93]⟩]⟩,
    ⟨Q.rat (11781) 5120, Q.rat (118041) 51200, [⟨Q.rat (1827) 760, true, [Q.rat (1) 34, Q.rat (-49) 99, Q.ofNat 1, Q.rat (-39) 97, Q.rat (-1) 33]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 53, Q.rat (19) 42, Q.ofInt (-1), Q.rat (38) 81]⟩]⟩,
    ⟨Q.rat (118041) 51200, Q.rat (231) 100, [⟨Q.rat (2176) 963, true, [Q.rat (2) 69, Q.rat (-30) 61, Q.ofNat 1, Q.rat (-5) 12, Q.rat (-1) 45]⟩, ⟨Q.ofNat 1, false, [Q.rat (-1) 47, Q.rat (28) 61, Q.ofInt (-1), Q.rat (7) 15]⟩]⟩
  ]

def cert_DW_mu_m2_g_1 : QMCertQ where
  mu := Q.ofInt (-2)
  g := Q.ofNat 1
  hg := by decide
  e_tail := Q.rat (-4) 3
  e_lb := Q.rat (11) 100
  k_max := 6
  subintervals := [
    ⟨Q.rat (-4) 3, Q.rat (-367) 600, [⟨Q.rat (7453) 950, false, [Q.rat (5) 17, Q.ofInt (-1), Q.rat (6) 19]⟩, ⟨Q.ofNat 1, true, [Q.rat (-9) 17, Q.ofNat 1, Q.rat (13) 20, Q.rat (-1) 3]⟩]⟩,
    ⟨Q.rat (-367) 600, Q.rat (-69) 160, [⟨Q.ofNat 1, true, [Q.rat (-2) 9, Q.rat (6) 11, Q.ofNat 1, Q.ofInt (-1), Q.rat (1) 6]⟩]⟩,
    ⟨Q.rat (-69) 160, Q.rat (-301) 1200, [⟨Q.rat (155) 381, true, [Q.rat (-3) 16, Q.rat (15) 17, Q.rat (5) 7, Q.ofInt (-1), Q.rat (3) 16]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 4, Q.rat (3) 5, Q.ofNat 1, Q.rat (-19) 20, Q.rat (3) 19]⟩]⟩,
    ⟨Q.rat (-301) 1200, Q.rat (-257) 1600, [⟨Q.ofNat 1, true, [Q.rat (-17) 78, Q.rat (16) 59, Q.ofNat 1, Q.rat (-67) 75, Q.rat (1) 5, Q.rat (-1) 86]⟩]⟩,
    ⟨Q.rat (-257) 1600, Q.rat (-169) 2400, [⟨Q.rat (238) 975, true, [Q.rat (-3) 16, Q.rat (16) 67, Q.ofNat 1, Q.rat (-93) 97, Q.rat (17) 70, Q.rat (-1) 57]⟩, ⟨Q.ofNat 1, true, [Q.rat (-5) 26, Q.rat (2) 11, Q.ofNat 1, Q.rat (-85) 97, Q.rat (20) 97, Q.rat (-1) 74]⟩]⟩,
    ⟨Q.rat (-169) 2400, Q.rat (-81) 3200, [⟨Q.rat (177) 503, true, [Q.rat (-4) 25, Q.rat (10) 61, Q.ofNat 1, Q.rat (-64) 67, Q.rat (25) 99, Q.rat (-1) 51]⟩, ⟨Q.ofNat 1, true, [Q.rat (-4) 25, Q.rat (3) 35, Q.ofNat 1, Q.rat (-83) 97, Q.rat (5) 24, Q.rat (-1) 68]⟩]⟩,
    ⟨Q.rat (-81) 3200, Q.rat (19) 960, [⟨Q.rat (372) 865, true, [Q.rat (-13) 96, Q.rat (7) 68, Q.ofNat 1, Q.rat (-83) 87, Q.rat (7) 27, Q.rat (-2) 95]⟩, ⟨Q.ofNat 1, true, [Q.rat (-4) 31, Q.ofNat 0, Q.ofNat 1, Q.rat (-71) 85, Q.rat (17) 82, Q.rat (-1) 65]⟩]⟩,
    ⟨Q.rat (19) 960, Q.rat (271) 6400, [⟨Q.ofNat 1, true, [Q.rat (-9) 88, Q.rat (-2) 53, Q.ofNat 1, Q.rat (-51) 59, Q.rat (5) 22, Q.rat (-1) 55]⟩]⟩,
    ⟨Q.rat (271) 6400, Q.rat (623) 9600, [⟨Q.ofNat 1, true, [Q.rat (-5) 62, Q.rat (-2) 21, Q.ofNat 1, Q.rat (-40) 47, Q.rat (12) 53, Q.rat (-1) 54]⟩]⟩,
    ⟨Q.rat (623) 9600, Q.rat (39) 512, [⟨Q.rat (307) 998, true, [Q.rat (-3) 46, Q.rat (-12) 97, Q.ofNat 1, Q.rat (-85) 99, Q.rat (7) 30, Q.rat (-1) 51]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 16, Q.rat (-14) 97, Q.ofNat 1, Q.rat (-47) 56, Q.rat (16) 71, Q.rat (-1) 54]⟩]⟩,
    ⟨Q.rat (39) 512, Q.rat (1679) 19200, [⟨Q.rat (518) 989, true, [Q.rat (-1) 19, Q.rat (-5) 32, Q.ofNat 1, Q.rat (-75) 88, Q.rat (7) 30, Q.rat (-1) 51]⟩, ⟨Q.ofNat 1, true, [Q.rat (-2) 41, Q.rat (-9) 50, Q.ofNat 1, Q.rat (-44) 53, Q.rat (13) 58, Q.rat (-1) 54]⟩]⟩,
    ⟨Q.rat (1679) 19200, Q.rat (3791) 38400, [⟨Q.rat (526) 969, true, [Q.rat (-1) 25, Q.rat (-18) 95, Q.ofNat 1, Q.rat (-11) 13, Q.rat (7) 30, Q.rat (-1) 50]⟩, ⟨Q.ofNat 1, true, [Q.rat (-3) 86, Q.rat (-7) 32, Q.ofNat 1, Q.rat (-59) 72, Q.rat (2) 9, Q.rat (-1) 53]⟩]⟩,
    ⟨Q.rat (3791) 38400, Q.rat (1603) 15360, [⟨Q.ofNat 1, true, [Q.rat (-1) 38, Q.rat (-18) 77, Q.ofNat 1, Q.rat (-33) 40, Q.rat (22) 97, Q.rat (-1) 52]⟩]⟩,
    ⟨Q.rat (1603) 15360, Q.rat (16463) 153600, [⟨Q.ofNat 1, true, [Q.rat (-1) 48, Q.rat (-24) 97, Q.ofNat 1, Q.rat (-23) 28, Q.rat (12) 53, Q.rat (-1) 52]⟩]⟩,
    ⟨Q.rat (16463) 153600, Q.rat (11) 100, [⟨Q.rat (67) 110, true, [Q.rat (-1) 57, Q.rat (-10) 39, Q.ofNat 1, Q.rat (-55) 67, Q.rat (22) 97, Q.rat (-1) 51]⟩, ⟨Q.ofNat 1, true, [Q.rat (-1) 60, Q.rat (-6) 23, Q.ofNat 1, Q.rat (-67) 82, Q.rat (16) 71, Q.rat (-1) 52]⟩]⟩
  ]

def cert_DW_mu_m5_g_1 : QMCertQ where
  mu := Q.ofInt (-5)
  g := Q.ofNat 1
  hg := by decide
  e_tail := Q.rat (-25) 3
  e_lb := Q.rat (-23) 5
  k_max := 5
  subintervals := [
    ⟨Q.rat (-25) 3, Q.rat (-97) 15, [⟨Q.ofNat 1, true, [Q.rat (-47) 60, Q.rat (-81) 94, Q.ofNat 1, Q.rat (-13) 94]⟩]⟩,
    ⟨Q.rat (-97) 15, Q.rat (-83) 15, [⟨Q.rat (181) 644, true, [Q.rat (-28) 123, Q.ofInt (-1), Q.rat (428) 431, Q.rat (-29) 150, Q.rat (4) 621]⟩, ⟨Q.ofNat 1, true, [Q.rat (-149) 661, Q.ofInt (-1), Q.rat (665) 712, Q.rat (-74) 431, Q.rat (4) 847]⟩]⟩,
    ⟨Q.rat (-83) 15, Q.rat (-76) 15, [⟨Q.rat (275) 949, true, [Q.rat (3) 38, Q.ofInt (-1), Q.rat (13) 15, Q.rat (-4) 19, Q.rat (1) 68]⟩, ⟨Q.ofNat 1, true, [Q.rat (2) 23, Q.ofInt (-1), Q.rat (52) 63, Q.rat (-5) 26, Q.rat (1) 78]⟩]⟩,
    ⟨Q.rat (-76) 15, Q.rat (-29) 6, [⟨Q.ofNat 1, true, [Q.rat (3) 19, Q.ofInt (-1), Q.rat (22) 27, Q.rat (-1) 5, Q.rat (1) 68]⟩]⟩,
    ⟨Q.rat (-29) 6, Q.rat (-283) 60, [⟨Q.ofNat 1, true, [Q.rat (7) 38, Q.ofInt (-1), Q.rat (67) 83, Q.rat (-20) 99, Q.rat (1) 66]⟩]⟩,
    ⟨Q.rat (-283) 60, Q.rat (-559) 120, [⟨Q.ofNat 1, true, [Q.rat (8) 41, Q.ofInt (-1), Q.rat (37) 46, Q.rat (-17) 84, Q.rat (1) 65]⟩]⟩,
    ⟨Q.rat (-559) 120, Q.rat (-23) 5, [⟨Q.rat (269) 750, true, [Q.rat (19) 96, Q.ofInt (-1), Q.rat (30) 37, Q.rat (-13) 63, Q.rat (1) 63]⟩, ⟨Q.ofNat 1, true, [Q.rat (19) 94, Q.ofInt (-1), Q.rat (53) 66, Q.rat (-15) 74, Q.rat (1) 64]⟩]⟩
  ]

def cert_MM_g_1_4_K3 : MMCertQ where
  g := Q.rat (1) 4
  hg := by decide
  t2_lb := Q.rat (183) 250
  t2_ub := Q.rat (371) 500
  k_max := 3
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (183) 500, [⟨Q.ofNat 1, false, [Q.rat (-5) 19, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (183) 500, Q.rat (549) 1000, [⟨Q.ofNat 1, false, [Q.rat (-7) 20, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (549) 1000, Q.rat (1281) 2000, [⟨Q.ofNat 1, false, [Q.rat (-10) 19, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (1281) 2000, Q.rat (549) 800, [⟨Q.ofNat 1, false, [Q.rat (13) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (549) 800, Q.rat (5673) 8000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (5673) 8000, Q.rat (11529) 16000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (14) 17]⟩]⟩,
    ⟨Q.rat (11529) 16000, Q.rat (23241) 32000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (3) 4]⟩]⟩,
    ⟨Q.rat (23241) 32000, Q.rat (183) 250, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (12) 17]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (371) 500, Q.rat (23873) 32000, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.ofInt (-1), Q.rat (6) 11]⟩]⟩,
    ⟨Q.rat (23873) 32000, Q.rat (12001) 16000, [⟨Q.ofNat 1, true, [Q.rat (1) 19, Q.ofInt (-1), Q.rat (2) 3]⟩]⟩,
    ⟨Q.rat (12001) 16000, Q.rat (1213) 1600, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.ofInt (-1), Q.rat (17) 20]⟩]⟩,
    ⟨Q.rat (1213) 1600, Q.rat (3097) 4000, [⟨Q.ofNat 1, true, [Q.rat (2) 19, Q.rat (5) 6, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (3097) 4000, Q.rat (1613) 2000, [⟨Q.ofNat 1, true, [Q.rat (-1) 14, Q.rat (-5) 9, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (1613) 2000, Q.rat (871) 1000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (-5) 13, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (871) 1000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (13) 19, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_1_4_K4 : MMCertQ where
  g := Q.rat (1) 4
  hg := by decide
  t2_lb := Q.rat (14813) 20000
  t2_ub := Q.rat (18519) 25000
  k_max := 4
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (14813) 40000, [⟨Q.ofNat 1, false, [Q.rat (-5) 19, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (14813) 40000, Q.rat (44439) 80000, [⟨Q.ofNat 1, false, [Q.rat (-6) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (44439) 80000, Q.rat (103691) 160000, [⟨Q.ofNat 1, false, [Q.rat (-9) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (103691) 160000, Q.rat (44439) 64000, [⟨Q.ofNat 1, false, [Q.rat (13) 16, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (44439) 64000, Q.rat (459203) 640000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (9) 10]⟩]⟩,
    ⟨Q.rat (459203) 640000, Q.rat (933219) 1280000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (3) 4]⟩]⟩,
    ⟨Q.rat (933219) 1280000, Q.rat (1881251) 2560000, [⟨Q.ofNat 1, false, [Q.rat (2) 13, Q.rat (17) 19, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (1881251) 2560000, Q.rat (755463) 1024000, [⟨Q.ofNat 1, false, [Q.rat (-2) 15, Q.ofInt (-1), Q.rat (4) 5]⟩]⟩,
    ⟨Q.rat (755463) 1024000, Q.rat (7569443) 10240000, [⟨Q.ofNat 1, false, [Q.rat (-1) 20, Q.ofInt (-1), Q.rat (12) 19]⟩]⟩,
    ⟨Q.rat (7569443) 10240000, Q.rat (15153699) 20480000, [⟨Q.ofNat 1, false, [Q.rat (2) 15, Q.ofInt (-1), Q.rat (10) 19]⟩]⟩,
    ⟨Q.rat (15153699) 20480000, Q.rat (30322211) 40960000, [⟨Q.ofNat 1, false, [Q.rat (5) 17, Q.ofInt (-1), Q.rat (9) 20]⟩]⟩,
    ⟨Q.rat (30322211) 40960000, Q.rat (12131847) 16384000, [⟨Q.ofNat 1, false, [Q.rat (2) 5, Q.ofInt (-1), Q.rat (7) 17]⟩]⟩,
    ⟨Q.rat (12131847) 16384000, Q.rat (121333283) 163840000, [⟨Q.ofNat 1, false, [Q.rat (8) 17, Q.ofInt (-1), Q.rat (5) 13]⟩]⟩,
    ⟨Q.rat (121333283) 163840000, Q.rat (14813) 20000, [⟨Q.ofNat 1, false, [Q.rat (10) 19, Q.ofInt (-1), Q.rat (4) 11]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (18519) 25000, Q.rat (15172061) 20480000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (8) 13, Q.ofInt (-1), Q.rat (1) 3]⟩]⟩,
    ⟨Q.rat (15172061) 20480000, Q.rat (37933393) 51200000, [⟨Q.ofNat 1, true, [Q.rat (1) 18, Q.rat (3) 8, Q.ofInt (-1), Q.rat (7) 18]⟩]⟩,
    ⟨Q.rat (37933393) 51200000, Q.rat (18969937) 25600000, [⟨Q.ofNat 1, true, [Q.rat (1) 11, Q.rat (3) 17, Q.ofInt (-1), Q.rat (9) 20]⟩]⟩,
    ⟨Q.rat (18969937) 25600000, Q.rat (9488209) 12800000, [⟨Q.ofNat 1, true, [Q.rat (1) 13, Q.ofNat 0, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (9488209) 12800000, Q.rat (949469) 1280000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-1) 11, Q.ofInt (-1), Q.rat (3) 5]⟩]⟩,
    ⟨Q.rat (949469) 1280000, Q.rat (2376913) 3200000, [⟨Q.ofNat 1, true, [Q.rat (3) 13, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (2376913) 3200000, Q.rat (1191697) 1600000, [⟨Q.ofNat 1, true, [Q.rat (3) 17, Q.ofInt (-1), Q.rat (7) 13]⟩]⟩,
    ⟨Q.rat (1191697) 1600000, Q.rat (599089) 800000, [⟨Q.ofNat 1, true, [Q.rat (1) 12, Q.ofInt (-1), Q.rat (12) 19]⟩]⟩,
    ⟨Q.rat (599089) 800000, Q.rat (60557) 80000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.ofInt (-1), Q.rat (9) 11]⟩]⟩,
    ⟨Q.rat (60557) 80000, Q.rat (154633) 200000, [⟨Q.ofNat 1, true, [Q.rat (2) 19, Q.rat (6) 7, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (154633) 200000, Q.rat (80557) 100000, [⟨Q.ofNat 1, true, [Q.rat (-1) 13, Q.rat (-9) 16, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (80557) 100000, Q.rat (43519) 50000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (-5) 13, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (43519) 50000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (13) 19, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_1_4_K5 : MMCertQ where
  g := Q.rat (1) 4
  hg := by decide
  t2_lb := Q.rat (370369) 500000
  t2_ub := Q.rat (370371) 500000
  k_max := 5
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (370369) 1000000, [⟨Q.ofNat 1, false, [Q.rat (-5) 19, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (370369) 1000000, Q.rat (1111107) 2000000, [⟨Q.ofNat 1, false, [Q.rat (-6) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (1111107) 2000000, Q.rat (2592583) 4000000, [⟨Q.ofNat 1, false, [Q.rat (-9) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (2592583) 4000000, Q.rat (1111107) 1600000, [⟨Q.ofNat 1, false, [Q.rat (13) 16, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (1111107) 1600000, Q.rat (11481439) 16000000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (9) 10]⟩]⟩,
    ⟨Q.rat (11481439) 16000000, Q.rat (23333247) 32000000, [⟨Q.ofNat 1, false, [Q.ofInt (-1), Q.rat (3) 4]⟩]⟩,
    ⟨Q.rat (23333247) 32000000, Q.rat (47036863) 64000000, [⟨Q.ofNat 1, false, [Q.rat (2) 13, Q.rat (9) 10, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (47036863) 64000000, Q.rat (18888819) 25600000, [⟨Q.ofNat 1, false, [Q.rat (-2) 15, Q.ofInt (-1), Q.rat (15) 19]⟩]⟩,
    ⟨Q.rat (18888819) 25600000, Q.rat (189258559) 256000000, [⟨Q.ofNat 1, false, [Q.ofNat 0, Q.ofInt (-1), Q.rat (5) 8]⟩]⟩,
    ⟨Q.rat (189258559) 256000000, Q.rat (378887487) 512000000, [⟨Q.ofNat 1, false, [Q.rat (3) 20, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (378887487) 512000000, Q.rat (758145343) 1024000000, [⟨Q.ofNat 1, false, [Q.rat (1) 3, Q.ofInt (-1), Q.rat (7) 16]⟩]⟩,
    ⟨Q.rat (758145343) 1024000000, Q.rat (303332211) 409600000, [⟨Q.ofNat 1, false, [Q.rat (9) 20, Q.ofInt (-1), Q.rat (7) 18]⟩]⟩,
    ⟨Q.rat (303332211) 409600000, Q.rat (3033692479) 4096000000, [⟨Q.ofNat 1, false, [Q.rat (10) 19, Q.ofInt (-1), Q.rat (7) 19]⟩]⟩,
    ⟨Q.rat (3033692479) 4096000000, Q.rat (6067755327) 8192000000, [⟨Q.ofNat 1, false, [Q.rat (3) 19, Q.rat (2) 17, Q.ofInt (-1), Q.rat (7) 16]⟩]⟩,
    ⟨Q.rat (6067755327) 8192000000, Q.rat (12135881023) 16384000000, [⟨Q.ofNat 1, false, [Q.rat (-1) 5, Q.rat (-5) 18, Q.ofNat 1, Q.rat (-7) 18]⟩]⟩,
    ⟨Q.rat (12135881023) 16384000000, Q.rat (4854426483) 6553600000, [⟨Q.ofNat 1, false, [Q.rat (-2) 13, Q.rat (-6) 13, Q.ofNat 1, Q.rat (-7) 20]⟩]⟩,
    ⟨Q.rat (4854426483) 6553600000, Q.rat (370369) 500000, [⟨Q.ofNat 1, false, [Q.rat (1) 20, Q.rat (-10) 13, Q.ofNat 1, Q.rat (-3) 10]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (370371) 500000, Q.rat (4854552697) 6553600000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (3) 13, Q.rat (3) 5, Q.ofInt (-1), Q.rat (4) 13]⟩]⟩,
    ⟨Q.rat (4854552697) 6553600000, Q.rat (12136446557) 16384000000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (4) 15, Q.rat (7) 18, Q.ofInt (-1), Q.rat (7) 20]⟩]⟩,
    ⟨Q.rat (12136446557) 16384000000, Q.rat (6068288093) 8192000000, [⟨Q.ofNat 1, true, [Q.rat (1) 10, Q.rat (-14) 17, Q.ofNat 1, Q.rat (-5) 17]⟩]⟩,
    ⟨Q.rat (6068288093) 8192000000, Q.rat (3034208861) 4096000000, [⟨Q.ofNat 1, true, [Q.rat (1) 14, Q.rat (-3) 4, Q.ofNat 1, Q.rat (-4) 13]⟩]⟩,
    ⟨Q.rat (3034208861) 4096000000, Q.rat (303433849) 409600000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (12) 19, Q.ofInt (-1), Q.rat (1) 3]⟩]⟩,
    ⟨Q.rat (303433849) 409600000, Q.rat (758649437) 1024000000, [⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (3) 7, Q.ofInt (-1), Q.rat (3) 8]⟩]⟩,
    ⟨Q.rat (758649437) 1024000000, Q.rat (379389533) 512000000, [⟨Q.ofNat 1, true, [Q.rat (1) 11, Q.rat (1) 5, Q.ofInt (-1), Q.rat (7) 16]⟩]⟩,
    ⟨Q.rat (379389533) 512000000, Q.rat (189759581) 256000000, [⟨Q.ofNat 1, true, [Q.rat (1) 13, Q.rat (1) 20, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (189759581) 256000000, Q.rat (18988921) 25600000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-1) 11, Q.ofInt (-1), Q.rat (3) 5]⟩]⟩,
    ⟨Q.rat (18988921) 25600000, Q.rat (47537117) 64000000, [⟨Q.ofNat 1, true, [Q.rat (3) 13, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (47537117) 64000000, Q.rat (23833373) 32000000, [⟨Q.ofNat 1, true, [Q.rat (3) 17, Q.ofInt (-1), Q.rat (7) 13]⟩]⟩,
    ⟨Q.rat (23833373) 32000000, Q.rat (11981501) 16000000, [⟨Q.ofNat 1, true, [Q.rat (1) 12, Q.ofInt (-1), Q.rat (12) 19]⟩]⟩,
    ⟨Q.rat (11981501) 16000000, Q.rat (1211113) 1600000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.ofInt (-1), Q.rat (9) 11]⟩]⟩,
    ⟨Q.rat (1211113) 1600000, Q.rat (3092597) 4000000, [⟨Q.ofNat 1, true, [Q.rat (2) 19, Q.rat (6) 7, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (3092597) 4000000, Q.rat (1611113) 2000000, [⟨Q.ofNat 1, true, [Q.rat (-1) 13, Q.rat (-9) 16, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (1611113) 2000000, Q.rat (870371) 1000000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (-5) 13, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (870371) 1000000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (13) 19, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_1_K3 : MMCertQ where
  g := Q.ofNat 1
  hg := by decide
  t2_lb := Q.rat (499) 1000
  t2_ub := Q.rat (519) 1000
  k_max := 3
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (499) 2000, [⟨Q.ofNat 1, false, [Q.rat (-2) 3, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (499) 2000, Q.rat (1497) 4000, [⟨Q.ofNat 1, false, [Q.rat (13) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (1497) 4000, Q.rat (499) 1000, [⟨Q.ofNat 1, false, [Q.rat (17) 19, Q.ofInt (-1)]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (519) 1000, Q.rat (1757) 3200, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.ofInt (-1), Q.rat (3) 4]⟩]⟩,
    ⟨Q.rat (1757) 3200, Q.rat (4633) 8000, [⟨Q.ofNat 1, true, [Q.rat (3) 19, Q.ofInt (-1), Q.rat (11) 13]⟩]⟩,
    ⟨Q.rat (4633) 8000, Q.rat (2557) 4000, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.ofInt (-1), Q.rat (16) 17]⟩]⟩,
    ⟨Q.rat (2557) 4000, Q.rat (1519) 2000, [⟨Q.ofNat 1, true, [Q.rat (8) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (1519) 2000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (8) 13, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_1_K4 : MMCertQ where
  g := Q.ofNat 1
  hg := by decide
  t2_lb := Q.rat (5157) 10000
  t2_ub := Q.rat (5163) 10000
  k_max := 4
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (5157) 20000, [⟨Q.ofNat 1, false, [Q.rat (-2) 3, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (5157) 20000, Q.rat (15471) 40000, [⟨Q.ofNat 1, false, [Q.rat (10) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (15471) 40000, Q.rat (36099) 80000, [⟨Q.ofNat 1, false, [Q.rat (13) 15, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (36099) 80000, Q.rat (15471) 32000, [⟨Q.ofNat 1, false, [Q.rat (16) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (15471) 32000, Q.rat (159867) 320000, [⟨Q.ofNat 1, false, [Q.ofNat 1, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (159867) 320000, Q.rat (324891) 640000, [⟨Q.ofNat 1, false, [Q.rat (4) 17, Q.ofInt (-1), Q.rat (13) 19]⟩]⟩,
    ⟨Q.rat (324891) 640000, Q.rat (654939) 1280000, [⟨Q.ofNat 1, false, [Q.rat (2) 7, Q.ofInt (-1), Q.rat (5) 8]⟩]⟩,
    ⟨Q.rat (654939) 1280000, Q.rat (263007) 512000, [⟨Q.ofNat 1, false, [Q.rat (6) 19, Q.ofInt (-1), Q.rat (7) 12]⟩]⟩,
    ⟨Q.rat (263007) 512000, Q.rat (5157) 10000, [⟨Q.ofNat 1, false, [Q.rat (6) 17, Q.ofInt (-1), Q.rat (11) 20]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (5163) 10000, Q.rat (265313) 512000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (6) 13, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (265313) 512000, Q.rat (665701) 1280000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (5) 14, Q.ofInt (-1), Q.rat (9) 16]⟩]⟩,
    ⟨Q.rat (665701) 1280000, Q.rat (335269) 640000, [⟨Q.ofNat 1, true, [Q.rat (2) 11, Q.ofInt (-1), Q.rat (12) 17]⟩]⟩,
    ⟨Q.rat (335269) 640000, Q.rat (170053) 320000, [⟨Q.ofNat 1, true, [Q.rat (3) 17, Q.ofInt (-1), Q.rat (8) 11]⟩]⟩,
    ⟨Q.rat (170053) 320000, Q.rat (17489) 32000, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.ofInt (-1), Q.rat (10) 13]⟩]⟩,
    ⟨Q.rat (17489) 32000, Q.rat (46141) 80000, [⟨Q.ofNat 1, true, [Q.rat (3) 19, Q.ofInt (-1), Q.rat (16) 19]⟩]⟩,
    ⟨Q.rat (46141) 80000, Q.rat (25489) 40000, [⟨Q.ofNat 1, true, [Q.rat (3) 19, Q.ofInt (-1), Q.rat (15) 16]⟩]⟩,
    ⟨Q.rat (25489) 40000, Q.rat (15163) 20000, [⟨Q.ofNat 1, true, [Q.rat (8) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (15163) 20000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (8) 13, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_1_K5 : MMCertQ where
  g := Q.ofNat 1
  hg := by decide
  t2_lb := Q.rat (51613) 100000
  t2_ub := Q.rat (1613) 3125
  k_max := 5
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (51613) 200000, [⟨Q.ofNat 1, false, [Q.rat (-2) 3, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (51613) 200000, Q.rat (154839) 400000, [⟨Q.ofNat 1, false, [Q.rat (10) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (154839) 400000, Q.rat (361291) 800000, [⟨Q.ofNat 1, false, [Q.rat (13) 15, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (361291) 800000, Q.rat (154839) 320000, [⟨Q.ofNat 1, false, [Q.rat (16) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (154839) 320000, Q.rat (1600003) 3200000, [⟨Q.ofNat 1, false, [Q.rat (1) 5, Q.ofInt (-1), Q.rat (10) 13]⟩]⟩,
    ⟨Q.rat (1600003) 3200000, Q.rat (3251619) 6400000, [⟨Q.ofNat 1, false, [Q.rat (4) 17, Q.ofInt (-1), Q.rat (13) 19]⟩]⟩,
    ⟨Q.rat (3251619) 6400000, Q.rat (6554851) 12800000, [⟨Q.ofNat 1, false, [Q.rat (5) 17, Q.ofInt (-1), Q.rat (8) 13]⟩]⟩,
    ⟨Q.rat (6554851) 12800000, Q.rat (2632263) 5120000, [⟨Q.ofNat 1, false, [Q.rat (1) 3, Q.ofInt (-1), Q.rat (11) 19]⟩]⟩,
    ⟨Q.rat (2632263) 5120000, Q.rat (26374243) 51200000, [⟨Q.ofNat 1, false, [Q.rat (6) 17, Q.ofInt (-1), Q.rat (11) 20]⟩]⟩,
    ⟨Q.rat (26374243) 51200000, Q.rat (52800099) 102400000, [⟨Q.ofNat 1, false, [Q.rat (7) 19, Q.ofInt (-1), Q.rat (7) 13]⟩]⟩,
    ⟨Q.rat (52800099) 102400000, Q.rat (105651811) 204800000, [⟨Q.ofNat 1, false, [Q.rat (-1) 20, Q.rat (6) 11, Q.ofInt (-1), Q.rat (9) 20]⟩]⟩,
    ⟨Q.rat (105651811) 204800000, Q.rat (51613) 100000, [⟨Q.ofNat 1, false, [Q.rat (-1) 10, Q.rat (2) 3, Q.ofInt (-1), Q.rat (2) 5]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (1613) 3125, Q.rat (165209) 320000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (-2) 17, Q.rat (13) 18, Q.ofInt (-1), Q.rat (5) 13]⟩]⟩,
    ⟨Q.rat (165209) 320000, Q.rat (413117) 800000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (5) 9, Q.ofInt (-1), Q.rat (4) 9]⟩]⟩,
    ⟨Q.rat (413117) 800000, Q.rat (206653) 400000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (8) 15, Q.ofInt (-1), Q.rat (5) 11]⟩]⟩,
    ⟨Q.rat (206653) 400000, Q.rat (103421) 200000, [⟨Q.ofNat 1, true, [Q.rat (-1) 20, Q.rat (1) 2, Q.ofInt (-1), Q.rat (9) 19]⟩]⟩,
    ⟨Q.rat (103421) 200000, Q.rat (10361) 20000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (7) 16, Q.ofInt (-1), Q.rat (1) 2]⟩]⟩,
    ⟨Q.rat (10361) 20000, Q.rat (25997) 50000, [⟨Q.ofNat 1, true, [Q.ofNat 0, Q.rat (4) 11, Q.ofInt (-1), Q.rat (5) 9]⟩]⟩,
    ⟨Q.rat (25997) 50000, Q.rat (13093) 25000, [⟨Q.ofNat 1, true, [Q.rat (2) 11, Q.ofInt (-1), Q.rat (12) 17]⟩]⟩,
    ⟨Q.rat (13093) 25000, Q.rat (6641) 12500, [⟨Q.ofNat 1, true, [Q.rat (3) 17, Q.ofInt (-1), Q.rat (8) 11]⟩]⟩,
    ⟨Q.rat (6641) 12500, Q.rat (683) 1250, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.ofInt (-1), Q.rat (10) 13]⟩]⟩,
    ⟨Q.rat (683) 1250, Q.rat (1802) 3125, [⟨Q.ofNat 1, true, [Q.rat (3) 19, Q.ofInt (-1), Q.rat (16) 19]⟩]⟩,
    ⟨Q.rat (1802) 3125, Q.rat (1991) 3125, [⟨Q.ofNat 1, true, [Q.rat (3) 19, Q.ofInt (-1), Q.rat (15) 16]⟩]⟩,
    ⟨Q.rat (1991) 3125, Q.rat (2369) 3125, [⟨Q.ofNat 1, true, [Q.rat (8) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (2369) 3125, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (8) 13, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_10_K3 : MMCertQ where
  g := Q.ofNat 10
  hg := by decide
  t2_lb := Q.rat (199) 1000
  t2_ub := Q.rat (27) 125
  k_max := 3
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (199) 2000, [⟨Q.ofNat 1, false, [Q.rat (7) 9, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (199) 2000, Q.rat (597) 4000, [⟨Q.ofNat 1, false, [Q.rat (5) 9, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (597) 4000, Q.rat (199) 1000, [⟨Q.ofNat 1, false, [Q.rat (9) 20, Q.ofInt (-1)]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (27) 125, Q.rat (701) 3200, [⟨Q.ofNat 1, true, [Q.rat (1) 20, Q.rat (-3) 5, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (701) 3200, Q.rat (1777) 8000, [⟨Q.ofNat 1, true, [Q.rat (1) 17, Q.rat (-5) 8, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (1777) 8000, Q.rat (913) 4000, [⟨Q.ofNat 1, true, [Q.rat (1) 13, Q.rat (-2) 3, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (913) 4000, Q.rat (481) 2000, [⟨Q.ofNat 1, true, [Q.rat (2) 19, Q.rat (-7) 9, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (481) 2000, Q.rat (53) 200, [⟨Q.ofNat 1, true, [Q.rat (3) 17, Q.ofInt (-1), Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (53) 200, Q.rat (157) 500, [⟨Q.ofNat 1, true, [Q.rat (3) 13, Q.ofInt (-1), Q.rat (7) 10]⟩]⟩,
    ⟨Q.rat (157) 500, Q.rat (103) 250, [⟨Q.ofNat 1, true, [Q.rat (7) 20, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (103) 250, Q.rat (76) 125, [⟨Q.ofNat 1, true, [Q.rat (7) 16, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (76) 125, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (9) 16, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_10_K4 : MMCertQ where
  g := Q.ofNat 10
  hg := by decide
  t2_lb := Q.rat (1061) 5000
  t2_ub := Q.rat (533) 2500
  k_max := 4
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (1061) 10000, [⟨Q.ofNat 1, false, [Q.rat (13) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (1061) 10000, Q.rat (3183) 20000, [⟨Q.ofNat 1, false, [Q.rat (7) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (3183) 20000, Q.rat (7427) 40000, [⟨Q.ofNat 1, false, [Q.rat (9) 20, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (7427) 40000, Q.rat (3183) 16000, [⟨Q.ofNat 1, false, [Q.rat (7) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (3183) 16000, Q.rat (32891) 160000, [⟨Q.ofNat 1, false, [Q.rat (5) 19, Q.ofInt (-1), Q.rat (5) 6]⟩]⟩,
    ⟨Q.rat (32891) 160000, Q.rat (66843) 320000, [⟨Q.ofNat 1, false, [Q.rat (1) 5, Q.rat (-19) 20, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (66843) 320000, Q.rat (1061) 5000, [⟨Q.ofNat 1, false, [Q.rat (7) 50, Q.rat (-21) 26, Q.ofNat 1]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (533) 2500, Q.rat (547759) 2560000, [⟨Q.ofNat 1, true, [Q.rat (-1) 85, Q.rat (25) 98, Q.rat (-68) 69, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (547759) 2560000, Q.rat (274863) 1280000, [⟨Q.ofNat 1, true, [Q.rat (-1) 57, Q.rat (24) 79, Q.ofInt (-1), Q.rat (61) 69]⟩]⟩,
    ⟨Q.rat (274863) 1280000, Q.rat (27683) 128000, [⟨Q.ofNat 1, true, [Q.rat (-2) 79, Q.rat (35) 96, Q.ofInt (-1), Q.rat (5) 7]⟩]⟩,
    ⟨Q.rat (27683) 128000, Q.rat (70191) 320000, [⟨Q.ofNat 1, true, [Q.rat (1) 19, Q.rat (-3) 5, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (70191) 320000, Q.rat (36079) 160000, [⟨Q.ofNat 1, true, [Q.rat (1) 15, Q.rat (-11) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (36079) 160000, Q.rat (19023) 80000, [⟨Q.ofNat 1, true, [Q.rat (1) 10, Q.rat (-3) 4, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (19023) 80000, Q.rat (2099) 8000, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.rat (-19) 20, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (2099) 8000, Q.rat (6231) 20000, [⟨Q.ofNat 1, true, [Q.rat (3) 13, Q.ofInt (-1), Q.rat (5) 7]⟩]⟩,
    ⟨Q.rat (6231) 20000, Q.rat (4099) 10000, [⟨Q.ofNat 1, true, [Q.rat (1) 3, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (4099) 10000, Q.rat (3033) 5000, [⟨Q.ofNat 1, true, [Q.rat (7) 16, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (3033) 5000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (9) 16, Q.ofInt (-1)]⟩]⟩
  ]

def cert_MM_g_10_K5 : MMCertQ where
  g := Q.ofNat 10
  hg := by decide
  t2_lb := Q.rat (5323) 25000
  t2_ub := Q.rat (10649) 50000
  k_max := 5
  lower_subintervals := [
    ⟨Q.ofNat 0, Q.rat (5323) 50000, [⟨Q.ofNat 1, false, [Q.rat (13) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (5323) 50000, Q.rat (15969) 100000, [⟨Q.ofNat 1, false, [Q.rat (7) 13, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (15969) 100000, Q.rat (37261) 200000, [⟨Q.ofNat 1, false, [Q.rat (9) 20, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (37261) 200000, Q.rat (15969) 80000, [⟨Q.ofNat 1, false, [Q.rat (7) 17, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (15969) 80000, Q.rat (165013) 800000, [⟨Q.ofNat 1, false, [Q.rat (1) 4, Q.ofInt (-1), Q.rat (6) 7]⟩]⟩,
    ⟨Q.rat (165013) 800000, Q.rat (335349) 1600000, [⟨Q.ofNat 1, false, [Q.rat (3) 16, Q.rat (-11) 12, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (335349) 1600000, Q.rat (676021) 3200000, [⟨Q.ofNat 1, false, [Q.rat (1) 7, Q.rat (-13) 16, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (676021) 3200000, Q.rat (271473) 1280000, [⟨Q.ofNat 1, false, [Q.rat (1) 8, Q.rat (-13) 17, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (271473) 1280000, Q.rat (2720053) 12800000, [⟨Q.ofNat 1, false, [Q.rat (-1) 17, Q.rat (9) 19, Q.ofInt (-1), Q.rat (3) 5]⟩]⟩,
    ⟨Q.rat (2720053) 12800000, Q.rat (5445429) 25600000, [⟨Q.ofNat 1, false, [Q.rat (-1) 20, Q.rat (2) 5, Q.ofInt (-1), Q.rat (3) 4]⟩]⟩,
    ⟨Q.rat (5445429) 25600000, Q.rat (5323) 25000, [⟨Q.ofNat 1, false, [Q.rat (-3) 97, Q.rat (19) 56, Q.ofInt (-1), Q.rat (33) 38]⟩]⟩
  ]
  upper_subintervals := [
    ⟨Q.rat (10649) 50000, Q.rat (87275959) 409600000, [⟨Q.ofNat 1, true, [Q.rat (1) 486, Q.rat (-71) 993, Q.rat (409) 892, Q.ofInt (-1), Q.rat (655) 931]⟩]⟩,
    ⟨Q.rat (87275959) 409600000, Q.rat (8731531) 40960000, [⟨Q.ofNat 1, true, [Q.rat (3) 775, Q.rat (-37) 337, Q.rat (262) 455, Q.ofInt (-1), Q.rat (487) 912]⟩]⟩,
    ⟨Q.rat (8731531) 40960000, Q.rat (21848503) 102400000, [⟨Q.ofNat 1, true, [Q.rat (-1) 100, Q.rat (19) 85, Q.rat (-14) 15, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (21848503) 102400000, Q.rat (10943927) 51200000, [⟨Q.ofNat 1, true, [Q.rat (-1) 86, Q.rat (25) 99, Q.rat (-51) 52, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (10943927) 51200000, Q.rat (5491639) 25600000, [⟨Q.ofNat 1, true, [Q.rat (-1) 63, Q.rat (23) 79, Q.ofInt (-1), Q.rat (23) 25]⟩]⟩,
    ⟨Q.rat (5491639) 25600000, Q.rat (553099) 2560000, [⟨Q.ofNat 1, true, [Q.rat (-1) 42, Q.rat (35) 99, Q.ofInt (-1), Q.rat (29) 39]⟩]⟩,
    ⟨Q.rat (553099) 2560000, Q.rat (1402423) 6400000, [⟨Q.ofNat 1, true, [Q.rat (1) 19, Q.rat (-3) 5, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (1402423) 6400000, Q.rat (720887) 3200000, [⟨Q.ofNat 1, true, [Q.rat (1) 15, Q.rat (-9) 14, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (720887) 3200000, Q.rat (380119) 1600000, [⟨Q.ofNat 1, true, [Q.rat (1) 11, Q.rat (-3) 4, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (380119) 1600000, Q.rat (41947) 160000, [⟨Q.ofNat 1, true, [Q.rat (1) 6, Q.rat (-19) 20, Q.ofNat 1]⟩]⟩,
    ⟨Q.rat (41947) 160000, Q.rat (124543) 400000, [⟨Q.ofNat 1, true, [Q.rat (3) 13, Q.ofInt (-1), Q.rat (5) 7]⟩]⟩,
    ⟨Q.rat (124543) 400000, Q.rat (81947) 200000, [⟨Q.ofNat 1, true, [Q.rat (1) 3, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (81947) 200000, Q.rat (60649) 100000, [⟨Q.ofNat 1, true, [Q.rat (7) 16, Q.ofInt (-1)]⟩]⟩,
    ⟨Q.rat (60649) 100000, Q.ofNat 1, [⟨Q.ofNat 1, true, [Q.rat (9) 16, Q.ofInt (-1)]⟩]⟩
  ]

end BootstrapSOS
