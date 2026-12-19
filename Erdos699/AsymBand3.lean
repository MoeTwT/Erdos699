module

public import Erdos699.AsymIntervals

/-! Exact modular inverses and cap trees on a consecutive group of intervals. -/

@[expose] public section
namespace Erdos699.Peaks.AsymCRT
open CapTree

set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def bands : List Band := [
  (126, [
    (2, 3, 67, 42, 171976872436014880366, 201, 200),
    (2, 5, 67, 28, 94156069575375176296, 201, 196),
    (2, 7, 67, 23, 183903969461011583688, 201, 194),
    (2, 11, 67, 19, 393921809485945833877, 201, 198),
    (3, 5, 42, 28, 74661662092478554813, 200, 196),
    (3, 7, 42, 23, 98983222548020166536, 200, 194),
    (3, 11, 42, 19, 24834878327078491307, 200, 198),
    (5, 7, 28, 23, 184163114731563682489, 196, 194),
    (5, 11, 28, 19, 373946069033710221185, 196, 198),
    (7, 11, 23, 19, 501745008666531717355, 194, 198),
    (13, 17, 18, 16, 264594299695550789336, 200, 197),
    (13, 19, 18, 15, 122065743598724228341, 200, 192),
    (17, 19, 16, 15, 29699466352033659030, 197, 192)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 7 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 8 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 7 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 8 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 7 (.split 9 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 5 (.split 2 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)) (.split 10 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 8 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 10 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 10 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 12 (.split 7 (.split 9 (.split 11 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 11 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 11 (.split 8 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 8 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))) (.split 7 (.split 9 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 5 (.split 2 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)) (.split 10 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 8 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 10 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 10 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))))))]),
  (151, [
    (2, 3, 80, 50, 756869147082466331867693, 240, 238),
    (2, 5, 80, 34, 332570755415339350126288, 240, 237),
    (2, 7, 80, 28, 843719088173072759008418, 240, 236),
    (2, 11, 80, 23, 6967337587920873246162481, 240, 239),
    (3, 5, 50, 34, 256152244158322699607833, 238, 237),
    (3, 7, 50, 28, 779542760773920381578241, 238, 236),
    (3, 11, 50, 23, 9326182863234656026072744, 238, 239),
    (5, 7, 34, 28, 784146418119867493569807, 237, 236),
    (5, 11, 34, 23, 4066755013940014751306843, 237, 239),
    (7, 11, 28, 23, 3043264307593584539826830, 236, 239),
    (13, 17, 21, 19, 1221503768892885617443460, 234, 233),
    (13, 19, 21, 18, 1020618816387871966425884, 234, 230),
    (17, 19, 19, 18, 586369226839116983831107, 233, 230)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 10 (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 12 (.split 11 (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))) (.split 10 (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))))))]),
  (181, [
    (2, 3, 95, 59, 22945201608006461015358654637, 285, 281),
    (2, 5, 95, 40, 6346202506992288179183229641, 285, 279),
    (2, 7, 95, 33, 27900004069416680588735280584, 285, 278),
    (2, 11, 95, 27, 34195958421904632921104320580, 285, 281),
    (3, 5, 59, 40, 3008566604347057512621681801, 281, 279),
    (3, 7, 59, 34, 203583706747049227208314727877, 281, 287),
    (3, 11, 59, 27, 7464693668434630068295069084, 281, 281),
    (5, 7, 40, 33, 37016762823678227980699521707, 279, 278),
    (5, 11, 40, 27, 51662936816136432747563626439, 279, 281),
    (7, 11, 33, 27, 42107476095077711564997500853, 278, 281),
    (13, 17, 25, 23, 303391616874222500450062340097, 278, 283),
    (13, 19, 25, 22, 8222860188673375730059461736, 278, 281),
    (17, 19, 23, 22, 10298449375988203256638489242, 283, 281)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 7 (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 7 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 7 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 7 (.split 9 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 10 (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 4 (.split 8 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 10 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 7 (.split 9 (.split 11 (.split 6 (.split 12 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 12 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 11 (.split 2 (.split 12 (.split 5 .leaf .leaf) (.split 5 .leaf .leaf)) (.split 12 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 10 (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 2 (.split 5 .leaf .leaf) (.split 0 .leaf .leaf))))) (.split 11 (.split 4 (.split 8 (.split 12 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 12 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 6 (.split 12 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 12 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 4 (.split 8 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 10 (.split 1 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)))))))]),
  (217, [
    (2, 3, 113, 71, 2355639997988489826815418153936772, 339, 338),
    (2, 5, 113, 48, 6666456982818486516092559925054139, 339, 335),
    (2, 7, 113, 40, 25958905169694004297795291926358503, 339, 337),
    (2, 11, 113, 32, 7678417064385952809738805661655665, 339, 333),
    (2, 13, 113, 30, 27310578009817583906189477252998587, 339, 334),
    (3, 5, 71, 48, 7840554664894238984316520336141086, 338, 335),
    (3, 7, 71, 40, 22936102095395973093073584924621560, 338, 337),
    (3, 11, 71, 32, 1476583843955923343574691712501112, 338, 333),
    (3, 13, 71, 30, 15636659774658143623606579479298871, 338, 334),
    (5, 7, 48, 40, 4789624679469587955798750582477897, 335, 337),
    (5, 11, 48, 32, 15901277208589491182144260153409852, 335, 333),
    (5, 13, 48, 30, 7739029973697431147706569540391903, 335, 334),
    (7, 11, 40, 32, 3508699952316295103806270121919252, 337, 333),
    (7, 13, 40, 30, 15700324670615321290678549450904144, 337, 334),
    (11, 17, 32, 27, 23237243194342632485793903402808172, 333, 332),
    (11, 19, 32, 26, 21832908540354572734987362027349522, 333, 332),
    (17, 19, 27, 26, 23523404721529350702351652461632015, 332, 332)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 9 (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 10 (.split 12 (.split 7 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 9 (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 10 (.split 12 (.split 7 (.split 3 .leaf .leaf) (.split 8 .leaf .leaf)) (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf))) (.split 11 (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf)) (.split 9 (.split 6 .leaf .leaf) (.split 5 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 14 (.split 11 (.split 13 (.split 8 (.split 4 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 9 (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 10 (.split 12 (.split 7 (.split 3 .leaf .leaf) (.split 8 .leaf .leaf)) (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf))) (.split 11 (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf)) (.split 9 (.split 6 .leaf .leaf) (.split 5 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 16 (.split 15 (.split 11 (.split 13 (.split 8 (.split 4 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 9 (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 10 (.split 12 (.split 7 (.split 3 .leaf .leaf) (.split 8 .leaf .leaf)) (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf))) (.split 11 (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf)) (.split 9 (.split 6 .leaf .leaf) (.split 5 .leaf .leaf))))) (.split 14 (.split 11 (.split 13 (.split 8 (.split 4 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 9 (.split 6 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 10 (.split 12 (.split 7 (.split 3 .leaf .leaf) (.split 8 .leaf .leaf)) (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf))) (.split 11 (.split 13 (.split 8 .leaf .leaf) (.split 6 .leaf .leaf)) (.split 9 (.split 6 .leaf .leaf) (.split 5 .leaf .leaf)))))))]),
  (260, [
    (2, 3, 134, 84, 15650645539028090258700908572269992092181, 402, 400),
    (2, 5, 134, 57, 11324350704140637287057768593344734777982, 402, 398),
    (2, 7, 134, 47, 20271959291458907798924522668618741327251, 402, 396),
    (2, 11, 134, 38, 19582292712873753162431342734886026936304, 402, 395),
    (3, 5, 84, 57, 18696194548571320356012906058509581707407, 400, 398),
    (3, 7, 84, 47, 23447646374338176457549350861856406648405, 400, 396),
    (3, 11, 84, 38, 25195022817782989188425353384887340642938, 400, 395),
    (5, 7, 57, 47, 32675045991419102621350014182624161045680, 398, 396),
    (5, 11, 57, 38, 12747898227282992943968840202760538905804, 398, 395),
    (7, 11, 47, 38, 9836558225958611601275569283017144489942, 396, 395),
    (13, 17, 36, 32, 23039662291619527953563431561787479744901, 400, 393),
    (13, 19, 36, 31, 68037909736859699224557040630667219610118, 400, 396),
    (17, 19, 32, 31, 6914559451594462389105043161045390282452, 393, 396)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 9 (.split 8 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 9 (.split 8 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 9 (.split 8 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 10 (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 10 (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 12 (.split 9 (.split 8 (.split 6 (.split 11 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 11 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 11 (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 7 (.split 5 (.split 11 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 11 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 11 (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))) (.split 9 (.split 8 (.split 10 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 10 (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 10 (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))))))]),
  (312, [
    (2, 3, 160, 100, 904569737476810364388377991712514324030109521033, 480, 476),
    (2, 5, 160, 68, 97108762118948156639095630945683378485167630388, 480, 474),
    (2, 7, 160, 56, 624730086569559328527880205240676155068129579071, 480, 472),
    (2, 11, 160, 46, 1541028986911119994118545161583626562445064420493, 480, 478),
    (3, 5, 100, 68, 1195046895398212456088934746993004777118572758292, 476, 474),
    (3, 7, 100, 56, 28664049224244193267896100374619250814215183737, 476, 472),
    (3, 11, 100, 46, 5342490069223942177569882949869511680310704917033, 476, 478),
    (5, 7, 68, 56, 292048209019417890550446306851088462634217037131, 474, 472),
    (5, 11, 68, 46, 6461007141185304710174191501938814832964977641489, 474, 478),
    (7, 11, 56, 46, 6572733985844897605410536611655019972936315447026, 472, 478),
    (13, 17, 43, 39, 1395999128988303886161446005626400108205734157103, 478, 479),
    (13, 19, 43, 37, 2051462306064739007453432875496635265850629016872, 478, 472),
    (17, 19, 39, 37, 2376913735601352019897713726405225280245199065932, 479, 472)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 7 (.split 5 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 4 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 7 (.split 5 (.split 9 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 2 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf))) (.split 6 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 0 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)))) (.split 4 (.split 8 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 1 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf))) (.split 6 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 0 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 7 (.split 5 (.split 9 (.split 11 (.split 12 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf))) (.split 11 (.split 12 (.split 2 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 2 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)))) (.split 11 (.split 12 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 6 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 0 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf))))) (.split 4 (.split 11 (.split 12 (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 8 (.split 3 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 8 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 1 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)))) (.split 11 (.split 12 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 6 (.split 10 (.split 3 .leaf .leaf) (.split 3 .leaf .leaf)) (.split 0 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)))))))]),
  (374, [
    (2, 3, 191, 120, 5083331555622156573385967829143249105028450291176106676705, 573, 571),
    (2, 5, 191, 83, 45694931686850611155577624699274774101566968274383051926381, 573, 579),
    (2, 7, 191, 68, 15350228604727069528516349068207656715064806063111540852972, 573, 573),
    (2, 11, 191, 55, 14630514823915470664994430090788564032961934458345206097794, 573, 571),
    (3, 5, 120, 82, 2034763950689801118503015900280842596917679684659863695992, 571, 572),
    (3, 7, 120, 68, 13682339611595501768354803235401069059154552336270137599289, 571, 573),
    (3, 11, 120, 55, 6757439590301908116764342030077482357057822788658318320596, 571, 571),
    (5, 7, 82, 68, 8359416487508225212419173196563966100553412341655293062591, 572, 573),
    (5, 11, 82, 55, 3873514750334972556504161995154847978401795292204259401443, 572, 571),
    (7, 11, 68, 55, 12522093105813830590221276641797300481925626670378125858482, 573, 571),
    (13, 17, 51, 46, 2124230237239289362768580575324504252487195289269272912136, 567, 565),
    (13, 19, 51, 44, 3419159543123471898762188237685707870548270895724844364182, 567, 561),
    (17, 19, 46, 44, 1102723597591049614920729333258350551607534795919575321129, 565, 561)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 10 (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf)))) (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 12 (.split 11 (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf)))) (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf))))) (.split 10 (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf)))) (.split 6 (.split 8 (.split 3 (.split 9 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 0 (.split 5 .leaf .leaf) (.split 2 .leaf .leaf)))))))]),
  (448, [
    (2, 3, 228, 143, 471426206124164414671612129583056142709134843247800006823740773533713, 684, 680),
    (2, 5, 228, 98, 1336821699705056951326996482625271504844137496710535576115803867664098, 684, 683),
    (2, 7, 228, 81, 1932986377233224136953499103118907069718717134022650318003597292959521, 684, 683),
    (2, 11, 228, 65, 116077297222974698834090416067290931408809965889695509467887755402499, 684, 675),
    (3, 5, 143, 98, 1172612771596176649632974203881580635506135583762156308839267988275021, 680, 683),
    (3, 7, 143, 81, 787796312068863865063587642679680549544282841540950133890738731668570, 680, 683),
    (3, 11, 143, 65, 78062285249705796359454843846972457038090314685887026476065810924606, 680, 675),
    (5, 7, 98, 81, 1345349376691790473926782141768932716163331987805857042141654228839326, 683, 683),
    (5, 11, 98, 65, 444314514974063467087895041980027428018763361701919778619934572235498, 683, 675),
    (7, 11, 81, 65, 216980929640399288829344586824892033652284241958178946605873259479377, 683, 675),
    (13, 17, 61, 55, 141671026746818108931154346016228840725195268739624854453700692366285, 678, 675),
    (13, 19, 61, 53, 663118796981417867687107361157060102451805945971760322761791862169301, 678, 676),
    (17, 19, 55, 53, 111813976536242194671884245109115919313827006739886053276899525935741, 675, 676)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 10 (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 12 (.split 11 (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))))) (.split 10 (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 6 (.split 8 (.split 9 (.split 3 .leaf .leaf) (.split 2 .leaf .leaf)) (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf))) (.split 4 (.split 7 (.split 2 .leaf .leaf) (.split 1 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))))))]),
  (537, [
    (2, 3, 273, 172, 29249494943297122871711797660724258710054979634570677063323286748542627673405270157, 819, 818),
    (2, 5, 273, 117, 5159472584153428620123767040155695211537411301374484976212686048816319331604245614, 819, 815),
    (2, 7, 273, 97, 41884258133721967216463033565491184570623631761411530272109707614053464052811656577, 819, 817),
    (2, 11, 273, 78, 17828631093424582138971480153558337778906269695830342296953816722941740851593585588, 819, 810),
    (3, 5, 172, 117, 7302241543028767908964718903245634185748575027764015749310048843467887368421197612, 818, 815),
    (3, 7, 172, 97, 34265648139697118287018334812551218137768717191345922865705910266837143188747211283, 818, 817),
    (3, 11, 172, 78, 12685299391649360736111365198807315879134340566613502926729274566015360116293861382, 818, 810),
    (5, 7, 117, 97, 18673530071696414615984382803473302126149576614017446440541662158247039482425697815, 815, 817),
    (5, 11, 117, 78, 7888654681218438624003949045215018820903909183698448654771135191514434071397614167, 815, 810),
    (7, 11, 97, 78, 2816860975919673655881941011095276921157797894893121091094524288432436573963284219, 817, 810),
    (13, 17, 73, 66, 10086085145524525906915862269921535349118851094981712787560326072188241691720781200, 811, 810),
    (13, 19, 73, 64, 104587171459863543875195123740829860718032604098860511576221206442117754080924654733, 811, 816),
    (17, 19, 66, 64, 121804093758836925381351929014000579951938928324267969975118299053191090153437402992, 810, 816)], [
    ((11,2,3,[2, 3, 5, 7]), (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))),
    ((13,3,3,[2, 3, 5, 7, 11]), (.split 8 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((16,3,6,[2, 3, 5, 7, 11, 13]), (.split 8 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))),
    ((18,4,6,[2, 3, 5, 7, 11, 13, 17]), (.split 10 (.split 8 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 8 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))))),
    ((20,5,9,[2, 3, 5, 7, 11, 13, 17, 19]), (.split 10 (.split 8 (.split 12 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 12 (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))))) (.split 8 (.split 11 (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 9 (.split 6 (.split 3 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)))) (.split 11 (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf))) (.split 7 (.split 5 (.split 2 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 4 (.split 1 .leaf .leaf) (.split 0 .leaf .leaf)))))))])]

private theorem checked : run 537 105 bands = true := by decide +kernel

theorem part3 {n i j d c : ℕ} {ps : List ℕ} (hi : j ≤ i) (ht : (j,d,c,ps) ∈ tiers)
    (hn : 34 ≤ n) (ha : 2^105 ≤ n) (hb : n < 2^537) :
    (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) :=
  segment hi ht hn ha hb checked

end Erdos699.Peaks.AsymCRT
