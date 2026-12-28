module

public import Erdos699.EightProfileBox
public import Erdos699.EightOrd0162Table
public import Erdos699.EightOrd6210Upper

/-!
# Rows and certificates for the staggered cells

A short list of endpoint changes rules out each of 109 cells.
The 56 inequalities used here are independent of the positions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed.Refined
open Finset Nine Nine.Combine ProductTree ProfileCover

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1000000000

def strips : List Row := [
  ⟨⟨1,1,0,0⟩, ⟨569605,940419,0,0⟩, 1502135⟩,
  ⟨⟨1,1,0,0⟩, ⟨576780,1000000,0,0⟩, 1551273⟩,
  ⟨⟨1,1,0,0⟩, ⟨630620,888453,0,0⟩, 1517460⟩,
  ⟨⟨1,1,0,0⟩, ⟨941765,547309,0,0⟩, 1486335⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,814735,648069⟩, 1461523⟩,
  ⟨⟨1,1,0,0⟩, ⟨666255,746600,0,0⟩, 1412855⟩,
  ⟨⟨1,0,0,1⟩, ⟨835618,0,0,664700⟩, 1500318⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,647666,779383,0⟩, 1425950⟩,
  ⟨⟨1,1,0,0⟩, ⟨706527,746545,0,0⟩, 1417000⟩,
  ⟨⟨1,0,1,0⟩, ⟨862950,0,660563,0⟩, 1522517⟩,
  ⟨⟨1,0,1,0⟩, ⟨825008,0,694671,0⟩, 1518892⟩,
  ⟨⟨1,0,0,1⟩, ⟨849360,0,0,661600⟩, 1510960⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,579716,837201⟩, 1411521⟩,
  ⟨⟨1,1,0,0⟩, ⟨886858,593491,0,0⟩, 1478945⟩,
  ⟨⟨1,0,0,1⟩, ⟨629378,0,0,883443⟩, 1512652⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,564288,842164⟩, 1406394⟩,
  ⟨⟨1,0,0,1⟩, ⟨750184,0,0,702011⟩, 1427730⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,632300,764490⟩, 1381665⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,703212,722469,0⟩, 1423518⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,812620,578734,0⟩, 1388742⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,770066,698293⟩, 1458014⟩,
  ⟨⟨1,0,0,1⟩, ⟨965220,0,0,677428⟩, 1594734⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,599131,790240⟩, 1385554⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,878297,477910,0⟩, 1354430⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,1000000,0,711571⟩, 1683970⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,864581,506635,0⟩, 1369982⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,852871,518198,0⟩, 1369504⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,838104,531982,0⟩, 1369375⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,855246,514372,0⟩, 1368821⟩,
  ⟨⟨1,0,1,0⟩, ⟨747613,0,743222,0⟩, 1490835⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,539804,861506⟩, 1401055⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,461531,887344⟩, 1348787⟩,
  ⟨⟨1,0,0,1⟩, ⟨632061,0,0,999386⟩, 1589138⟩,
  ⟨⟨0,1,0,1⟩, ⟨0,874678,0,901392⟩, 1775560⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,905616,448681,0⟩, 1348482⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,410978,931683⟩, 1341729⟩,
  ⟨⟨1,1,0,1⟩, ⟨583576,820500,0,785000⟩, 2189076⟩,
  ⟨⟨1,0,0,1⟩, ⟨720000,0,0,789426⟩, 1509426⟩,
  ⟨⟨1,1,0,0⟩, ⟨839622,665058,0,0⟩, 1504680⟩,
  ⟨⟨1,1,0,0⟩, ⟨654000,807514,0,0⟩, 1461514⟩,
  ⟨⟨1,1,0,0⟩, ⟨656000,796406,0,0⟩, 1452406⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,939125,373842,0⟩, 1312719⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,924382,389696,0⟩, 1312944⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,678375,757182,0⟩, 1431177⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,751192,628844,0⟩, 1377008⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,618097,834559,0⟩, 1451912⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,596236,866902,0⟩, 1458009⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,842787,603841⟩, 1446265⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,872993,599069⟩, 1471443⟩,
  ⟨⟨1,0,1,0⟩, ⟨720113,0,794566,0⟩, 1514679⟩,
  ⟨⟨1,0,1,0⟩, ⟨647613,0,880895,0⟩, 1528508⟩,
  ⟨⟨1,0,1,0⟩, ⟨699111,0,848900,0⟩, 1548011⟩,
  ⟨⟨1,0,0,1⟩, ⟨1000000,0,0,617730⟩, 1589461⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,843706,526114,0⟩, 1369253⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,868689,502295,0⟩, 1370060⟩,
  ⟨⟨1,1,0,0⟩, ⟨628775,915382,0,0⟩, 1538717⟩]

theorem strips_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (ho : Valid Ord0413.table (levels n)) (he : Valid extra (levels n))
    (hnw : Valid Ord0162.table (levels n)) : Valid strips (levels n) := by
  unfold Valid strips
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨valid_fetch hnw 0,
    valid_fetch hnw 1,
    valid_fetch hnw 3,
    valid_fetch hnw 5,
    valid_fetch hnw 7,
    valid_fetch hnw 12,
    valid_fetch hnw 13,
    valid_fetch hnw 16,
    valid_fetch hnw 19,
    valid_fetch hnw 27,
    valid_fetch hnw 35,
    valid_fetch hnw 41,
    valid_fetch hnw 45,
    valid_fetch hnw 47,
    valid_fetch hnw 51,
    valid_fetch hnw 66,
    valid_fetch hnw 84,
    valid_fetch hnw 85,
    valid_fetch hnw 86,
    valid_fetch hnw 93,
    valid_fetch hnw 100,
    valid_fetch hnw 103,
    valid_fetch hnw 111,
    valid_fetch hnw 120,
    valid_fetch hnw 122,
    valid_fetch hnw 123,
    valid_fetch hnw 125,
    valid_fetch hnw 126,
    valid_fetch hnw 127,
    valid_fetch hnw 152,
    valid_fetch hnw 156,
    valid_fetch hnw 158,
    valid_fetch hnw 164,
    valid_fetch hnw 167,
    valid_fetch hnw 168,
    valid_fetch hnw 170,
    valid_fetch hnw 174,
    valid_fetch hnw 192,
    valid_fetch hnw 196,
    valid_fetch hnw 390,
    valid_fetch hnw 392,
    valid_fetch he 17,
    valid_fetch he 18,
    valid_fetch ho 5,
    valid_fetch ho 7,
    valid_fetch ho 11,
    valid_fetch ho 13,
    valid_fetch ho 15,
    valid_fetch ho 20,
    valid_fetch ho 27,
    valid_fetch ho 28,
    valid_fetch ho 29,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 45,
    valid_fetch (Ord6210.valid hin.large hin.hn14) 80,
    valid_fetch (Ord7021.valid hin) 73,
    valid_fetch (Ord0341.valid hin) 57, fun _ => trivial⟩

def certificates : List (Cell × List Move) := [
  ((0,2,6), [
    .upper 33 .b 874167, .lower 0 .a 138091, .lower 3 .c 413795,
    .lower 4 .d 943559, .upper 35 .a 138091]),
  ((0,2,7), [
    .upper 34 .b 899800, .upper 54 .c 501370, .lower 3 .b 877030,
    .lower 3 .c 478600, .lower 6 .a 120588, .upper 23 .a 120588]),
  ((1,1,6), [
    .upper 15 .c 564229, .upper 31 .d 887255, .lower 5 .c 540923,
    .lower 5 .d 863949, .lower 8 .a 180344, .upper 30 .a 180344]),
  ((1,1,7), [
    .upper 15 .c 564229, .upper 31 .d 887255, .lower 5 .c 540923,
    .lower 5 .d 863949, .lower 8 .a 104979, .upper 30 .a 104979]),
  ((1,3,7), [
    .upper 23 .c 476132, .upper 42 .b 923247, .lower 3 .b 902268,
    .lower 3 .c 455153, .lower 6 .a 197744, .upper 34 .a 197744]),
  ((1,4,7), [
    .upper 23 .c 476132, .upper 42 .b 923247, .lower 3 .b 902268,
    .lower 3 .c 455153, .lower 6 .a 273109, .upper 34 .a 273109]),
  ((1,5,7), [
    .lower 4 .d 697143, .upper 24 .b 986825, .upper 24 .d 709556,
    .lower 4 .a 999999]),
  ((1,6,0), [
    .upper 14 .a 629208, .upper 32 .d 978516, .lower 2 .a 626148,
    .lower 2 .d 975456, .upper 32 .a 626148]),
  ((1,6,6), [
    .lower 4 .d 697143, .upper 24 .b 986825, .upper 24 .d 709556,
    .lower 4 .a 999999]),
  ((1,6,7), [
    .lower 0 .a 374011, .lower 3 .c 378401, .upper 41 .a 374011]),
  ((1,7,5), [
    .lower 4 .d 697143, .upper 24 .b 986825, .upper 24 .d 709556,
    .lower 4 .a 999999]),
  ((1,8,2), [
    .upper 36 .d 784999, .lower 2 .a 638789, .lower 4 .b 912143,
    .upper 2 .a 638789]),
  ((1,8,4), [
    .lower 0 .a 554887, .upper 0 .a 561715, .upper 1 .b 996384,
    .lower 0 .a 558502, .lower 0 .b 993171, .upper 1 .a 558502]),
  ((1,8,5), [
    .lower 0 .a 554887, .upper 1 .a 561786, .upper 1 .b 996384,
    .lower 0 .a 558502, .lower 0 .b 993100, .upper 1 .a 558502]),
  ((2,1,5), [
    .upper 30 .c 539548, .upper 31 .d 887255, .lower 5 .a 999999]),
  ((2,1,6), [
    .upper 15 .d 842105, .upper 22 .c 595313, .lower 5 .c 586073,
    .lower 5 .d 832865, .lower 8 .a 254702, .upper 12 .a 254702]),
  ((2,1,7), [
    .upper 12 .d 831804, .upper 17 .c 617174, .lower 5 .c 596374,
    .lower 5 .d 811004, .lower 8 .a 167777, .upper 22 .a 167777]),
  ((2,4,7), [
    .upper 23 .b 876519, .upper 27 .c 531270, .lower 3 .b 847130,
    .lower 3 .c 501881, .upper 53 .c 525546, .upper 54 .b 868177,
    .lower 3 .b 852854, .lower 3 .c 510223, .upper 25 .b 863346,
    .upper 26 .c 516648, .lower 3 .b 861752, .lower 3 .c 515054,
    .lower 6 .a 352786, .upper 28 .a 352786]),
  ((2,5,7), [
    .upper 34 .c 442865, .upper 42 .b 923247, .lower 3 .a 999999]),
  ((2,6,0), [
    .upper 14 .d 883273, .upper 37 .a 719999, .lower 2 .a 719999]),
  ((2,7,1), [
    .upper 8 .a 683754, .upper 8 .b 746086, .lower 0 .a 683754]),
  ((2,7,2), [
    .upper 5 .a 666254, .upper 39 .b 807513, .lower 0 .a 656935,
    .lower 0 .b 798194, .upper 40 .a 656935]),
  ((2,8,3), [
    .upper 2 .b 886839, .upper 5 .a 666254, .lower 0 .a 666254]),
  ((3,1,4), [
    .upper 22 .c 595313, .upper 30 .d 861408, .lower 5 .c 566770,
    .lower 5 .d 832865, .upper 12 .c 578654, .upper 15 .d 842105,
    .lower 5 .a 999999]),
  ((3,1,5), [
    .upper 22 .c 595313, .upper 30 .d 861250, .lower 5 .c 566928,
    .lower 5 .d 832865, .upper 12 .c 578654, .upper 15 .d 842105,
    .lower 5 .a 999999]),
  ((3,1,8), [
    .upper 18 .b 702995, .upper 43 .c 752801, .lower 3 .a 999999]),
  ((3,5,7), [
    .upper 26 .c 516632, .upper 34 .b 899800, .lower 3 .b 861768,
    .lower 3 .c 478600, .upper 23 .b 876519, .upper 28 .c 513574,
    .lower 3 .b 864826, .lower 3 .c 501881, .upper 25 .c 505400,
    .upper 54 .b 868177, .lower 3 .a 999999]),
  ((3,6,7), [
    .upper 34 .b 899800, .upper 54 .c 501370, .lower 3 .b 877030,
    .lower 3 .c 478600, .lower 6 .a 482340, .upper 23 .a 482340]),
  ((3,7,2), [
    .upper 8 .b 710472, .lower 0 .a 753976, .lower 4 .d 685210,
    .upper 16 .a 753976]),
  ((3,8,4), [
    .upper 2 .b 886839, .upper 5 .a 666254, .lower 0 .a 666254]),
  ((3,8,5), [
    .upper 5 .a 666254, .upper 55 .b 913022, .lower 0 .a 641864,
    .lower 0 .b 888632, .upper 2 .a 641864]),
  ((3,8,6), [
    .lower 0 .a 554887, .upper 0 .a 561715, .upper 1 .b 996384,
    .lower 0 .a 558502, .lower 0 .b 993171, .upper 1 .a 558502]),
  ((4,0,7), [
    .upper 4 .c 813453, .upper 20 .d 687947, .lower 5 .a 999999]),
  ((4,0,8), [
    .upper 4 .c 813453, .upper 7 .b 646566, .lower 3 .a 999999]),
  ((4,1,2), [
    .upper 15 .c 564229, .upper 31 .d 887255, .lower 5 .c 540923,
    .lower 5 .d 863949, .lower 8 .a 542096, .upper 30 .a 542096]),
  ((4,1,3), [
    .upper 15 .c 564229, .upper 31 .d 887255, .lower 5 .c 540923,
    .lower 5 .d 863949, .lower 8 .a 466731, .upper 30 .a 466731]),
  ((4,1,4), [
    .upper 17 .c 617174, .upper 22 .d 786422, .lower 5 .a 999999]),
  ((4,1,5), [
    .upper 17 .c 628787, .upper 22 .d 786422, .lower 5 .a 999999]),
  ((4,2,0), [
    .upper 14 .a 629208, .upper 32 .d 978516, .lower 2 .a 626148,
    .lower 2 .d 975456, .upper 32 .a 626148]),
  ((4,2,8), [
    .upper 18 .c 720418, .upper 44 .b 748163, .lower 3 .a 999999]),
  ((4,3,0), [
    .upper 14 .d 883273, .upper 37 .a 719999, .lower 2 .a 719999]),
  ((4,3,8), [
    .upper 18 .c 720305, .upper 44 .b 748163, .lower 3 .a 999999]),
  ((4,4,8), [
    .upper 19 .b 810007, .upper 44 .c 625815, .lower 3 .a 999999]),
  ((4,6,1), [
    .upper 6 .a 835617, .upper 16 .d 677545, .lower 2 .a 835617]),
  ((4,7,1), [
    .upper 11 .a 849359, .upper 16 .d 677545, .lower 2 .a 836681,
    .lower 2 .d 664867, .upper 6 .a 836681]),
  ((4,7,7), [
    .upper 23 .c 476132, .upper 42 .b 923247, .lower 3 .b 902268,
    .lower 3 .c 455153, .lower 6 .a 559496, .upper 34 .a 559496]),
  ((4,8,1), [
    .upper 13 .a 885453, .upper 38 .b 665057, .lower 0 .a 885453]),
  ((4,8,6), [
    .upper 0 .b 932529, .upper 5 .a 666254, .lower 0 .a 622357,
    .lower 0 .b 888632, .upper 2 .a 629006, .lower 0 .b 925880,
    .lower 6 .c 397340, .upper 42 .a 622357]),
  ((4,8,7), [
    .upper 2 .a 629006, .upper 42 .b 923247, .lower 0 .a 629006]),
  ((5,0,7), [
    .upper 4 .d 646787, .upper 47 .c 842423, .lower 5 .a 999999]),
  ((5,0,8), [
    .upper 47 .d 603477, .upper 48 .c 872373, .lower 5 .a 999999]),
  ((5,1,1), [
    .upper 30 .c 539548, .upper 31 .d 887255, .lower 5 .a 999999]),
  ((5,1,2), [
    .upper 15 .d 842105, .upper 22 .c 595313, .lower 5 .c 586073,
    .lower 5 .d 832865, .lower 8 .a 616454, .upper 12 .a 616454]),
  ((5,1,3), [
    .upper 12 .d 831804, .upper 17 .c 617174, .lower 5 .c 596374,
    .lower 5 .d 811004, .lower 8 .a 529529, .upper 22 .a 529529]),
  ((5,2,0), [
    .upper 14 .d 883273, .upper 37 .a 719999, .lower 2 .a 719999]),
  ((5,3,8), [
    .upper 7 .c 778283, .upper 18 .b 701048, .lower 3 .b 690555,
    .lower 3 .c 767790, .lower 6 .a 434325, .upper 43 .a 434325]),
  ((5,4,8), [
    .upper 18 .c 720305, .upper 44 .b 748163, .lower 3 .a 999999]),
  ((5,7,0), [
    .upper 21 .d 667579, .upper 52 .a 972240, .lower 2 .a 937085,
    .lower 2 .d 632424, .upper 21 .a 962308, .upper 21 .d 657647,
    .lower 2 .a 947017, .lower 2 .d 642356, .upper 21 .a 952376,
    .upper 21 .d 647715, .lower 2 .a 952376]),
  ((5,7,5), [
    .upper 8 .a 683754, .upper 8 .b 746086, .lower 0 .a 683754]),
  ((5,7,6), [
    .upper 5 .a 666254, .upper 39 .b 807513, .lower 0 .a 656935,
    .lower 0 .b 798194, .upper 40 .a 656935]),
  ((5,8,1), [
    .upper 3 .a 939025, .upper 13 .b 592086, .lower 0 .a 939025]),
  ((5,8,2), [
    .upper 13 .a 885453, .upper 38 .b 665057, .lower 0 .a 885453]),
  ((5,8,3), [
    .upper 8 .b 710472, .upper 13 .a 885453, .lower 0 .a 844414,
    .lower 0 .b 669433, .upper 38 .a 844414]),
  ((5,8,7), [
    .upper 2 .b 886839, .upper 5 .a 666254, .lower 0 .a 666254]),
  ((6,0,5), [
    .upper 4 .c 814156, .upper 20 .d 687947, .lower 5 .a 999999]),
  ((6,0,6), [
    .upper 4 .d 646787, .upper 47 .c 842423, .lower 5 .a 999999]),
  ((6,1,1), [
    .upper 22 .c 595313, .upper 30 .d 861250, .lower 5 .c 566928,
    .lower 5 .d 832865, .upper 12 .c 578654, .upper 15 .d 842105,
    .lower 5 .a 999999]),
  ((6,2,1), [
    .upper 16 .a 725718, .lower 2 .d 788508, .upper 22 .c 597044,
    .lower 8 .d 791402, .upper 22 .c 595313, .upper 37 .a 719999,
    .lower 1 .a 719999]),
  ((6,4,8), [
    .upper 7 .c 778283, .upper 18 .b 701048, .lower 3 .b 690555,
    .lower 3 .c 767790, .lower 6 .a 509690, .upper 43 .a 509690]),
  ((6,5,0), [
    .upper 6 .d 664699, .upper 21 .a 947367, .lower 2 .a 939965,
    .lower 2 .d 657297, .upper 21 .a 939965]),
  ((6,5,8), [
    .upper 18 .b 702995, .upper 43 .c 752801, .lower 3 .a 999999]),
  ((6,6,0), [
    .upper 6 .d 664699, .upper 21 .a 962440, .lower 2 .a 939965,
    .lower 2 .d 642224, .upper 21 .a 952508, .upper 21 .d 654767,
    .lower 2 .a 949897, .lower 2 .d 652156, .upper 21 .a 949897]),
  ((6,7,0), [
    .lower 2 .d 604665, .upper 52 .a 987445]),
  ((6,7,7), [
    .upper 5 .a 666254, .lower 0 .b 798194, .lower 1 .c 589522,
    .upper 19 .b 810007, .upper 40 .a 655999, .lower 0 .a 654441,
    .lower 0 .b 808449, .upper 39 .a 654441]),
  ((6,8,2), [
    .upper 3 .a 939025, .upper 13 .b 592086, .lower 0 .a 939025]),
  ((6,8,4), [
    .upper 8 .b 710472, .upper 38 .a 839621, .lower 0 .a 839621]),
  ((7,0,3), [
    .upper 4 .c 813453, .upper 20 .d 687947, .lower 5 .a 999999]),
  ((7,0,4), [
    .upper 4 .c 813453, .upper 20 .d 687947, .lower 5 .a 999999]),
  ((7,1,1), [
    .upper 16 .a 725718, .upper 17 .c 628787, .lower 1 .a 725718]),
  ((7,2,1), [
    .upper 6 .a 835617, .upper 16 .d 677545, .lower 2 .a 835617]),
  ((7,3,1), [
    .upper 11 .a 849359, .upper 16 .d 677545, .lower 2 .a 836681,
    .lower 2 .d 664867, .upper 6 .a 836681]),
  ((7,5,0), [
    .lower 2 .d 604665, .upper 21 .d 637433, .upper 52 .a 984794,
    .lower 2 .a 967231, .lower 2 .d 619870, .upper 21 .d 629513,
    .upper 52 .a 971730, .lower 2 .a 971730]),
  ((7,6,0), [
    .lower 2 .d 604665, .upper 52 .a 984794, .upper 52 .d 617087,
    .lower 2 .a 984794]),
  ((7,6,8), [
    .upper 18 .c 720418, .upper 44 .b 748163, .lower 3 .a 999999]),
  ((7,8,3), [
    .lower 0 .b 554887, .upper 3 .a 957299]),
  ((7,8,4), [
    .upper 13 .a 885453, .upper 38 .b 665057, .lower 0 .a 885453]),
  ((7,8,5), [
    .upper 13 .a 885453, .upper 38 .b 665057, .lower 0 .a 885453]),
  ((8,0,3), [
    .upper 4 .d 646787, .upper 47 .c 842423, .lower 5 .a 999999]),
  ((8,0,4), [
    .upper 47 .d 603477, .upper 48 .c 872373, .lower 5 .a 999999]),
  ((8,1,2), [
    .upper 29 .a 747612, .upper 49 .c 794565, .lower 1 .a 747612]),
  ((8,2,1), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286]),
  ((8,2,3), [
    .upper 29 .a 747612, .upper 49 .c 794565, .lower 1 .a 747612]),
  ((8,3,0), [
    .upper 21 .d 667579, .upper 52 .a 972240, .lower 2 .a 937085,
    .lower 2 .d 632424, .upper 21 .a 962308, .upper 21 .d 657647,
    .lower 2 .a 947017, .lower 2 .d 642356, .upper 21 .a 952376,
    .upper 21 .d 647715, .lower 2 .a 952376]),
  ((8,3,2), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286]),
  ((8,3,4), [
    .upper 29 .a 747612, .upper 49 .c 794565, .lower 1 .a 747612]),
  ((8,4,0), [
    .lower 2 .d 604665, .upper 21 .d 652506, .upper 52 .a 984794,
    .lower 2 .a 952158, .lower 2 .d 619870, .upper 21 .d 642574,
    .upper 52 .a 971730, .lower 2 .a 962090, .lower 2 .d 632934,
    .upper 21 .a 962090]),
  ((8,4,3), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286]),
  ((8,4,5), [
    .upper 29 .a 747612, .upper 49 .c 794565, .lower 1 .a 747612]),
  ((8,5,4), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286]),
  ((8,5,6), [
    .upper 29 .a 747612, .upper 49 .c 794565, .lower 1 .a 747612]),
  ((8,5,8), [
    .upper 45 .b 617352, .upper 50 .c 880894, .lower 3 .c 851486,
    .lower 6 .a 686724, .upper 51 .a 699110, .lower 6 .b 604966,
    .lower 6 .c 868508, .upper 46 .a 686724]),
  ((8,6,5), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286]),
  ((8,6,7), [
    .upper 29 .a 747612, .upper 49 .c 794565, .lower 1 .a 747612]),
  ((8,6,8), [
    .upper 43 .b 673994, .lower 3 .c 794844, .upper 7 .b 646566,
    .upper 49 .a 720112, .lower 0 .a 720112]),
  ((8,7,6), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286]),
  ((8,7,8), [
    .upper 7 .c 778283, .upper 29 .a 747612, .lower 1 .a 747612]),
  ((8,8,5), [
    .upper 3 .a 939025, .upper 13 .b 592086, .lower 0 .a 939025]),
  ((8,8,6), [
    .upper 13 .a 885453, .upper 38 .b 665057, .lower 0 .a 885453]),
  ((8,8,7), [
    .upper 9 .a 862286, .upper 10 .c 693883, .lower 1 .a 862286])]

theorem certificates_checked : certificates.all (checks strips) = true := by decide +kernel

def retained := centers.filter fun t => t ∉ certificates.map Prod.fst

theorem retained_card : retained.card = 354 := by decide +kernel

theorem retained_steps : (∑ t ∈ retained, steps t) = 5854 := by decide +kernel

end Erdos699.Peaks.Eight.ProfileSpeed.Refined
