module

public import Erdos699.EightCuts237Fourth
public import Erdos699.EightCuts237Third
public import Erdos699.NineGain3021
public import Erdos699.NineGainRows
public import Erdos699.NineGainScale
public import Erdos699.CapTree
public import Erdos699.EightEarly37
public import Erdos699.EightEarlyBothPairs
public import Erdos699.EightEarlyEndSixPairs
public import Erdos699.EightEarlyFlatSevenPairs
public import Erdos699.EightEarlyFlatThreePairs
public import Erdos699.EightEarlyLastFiveSmall
public import Erdos699.EightEarlyOnlyFourPairs
public import Erdos699.EightEarlySevenPairs
public import Erdos699.EightEarlySides1602Pairs
public import Erdos699.EightEarlySides1620Pairs
public import Erdos699.EightEarlySides6012Pairs
public import Erdos699.EightEarlyTrimSevenPairs
public import Erdos699.EightEarlyVarSevenPairs
public import Erdos699.EightEarlyVarThreePairs
public import Erdos699.EightEarlyWideFourPairs
public import Erdos699.EightFourthAPairs
public import Erdos699.EightGrowth
public import Erdos699.EightSixLeftBlock0
public import Erdos699.EightSixLeftBlock1
public import Erdos699.EightSixLeftBlock2
public import Erdos699.EightSixRightBlock0
public import Erdos699.EightSixRightBlock1
public import Erdos699.EightSixRightBlock2
public import Erdos699.EightSixRightBlock3
public import Erdos699.EightStrongerCross
public import Erdos699.EightStrongerEast
public import Erdos699.EightStrongerNext
public import Erdos699.EightStrongerPairs
public import Erdos699.EightStrongerWest
public import Erdos699.NinePairBounds
public import Erdos699.NineTwoThree

import all Erdos699.EightClips1430Rows
import all Erdos699.EightCommonPairs
import all Erdos699.EightEarlyFlatSevenPairs
import all Erdos699.EightEarlyFlip0261Part0
import all Erdos699.EightEarlyFlip2170Part0
import all Erdos699.EightEarlyFlip4201Part1
import all Erdos699.EightEarlyFlip4201Part6
import all Erdos699.EightEarlyRoad2001Part1
import all Erdos699.EightEarlyRoad2120Part2
import all Erdos699.EightJoint35PairsB
import all Erdos699.EightProduct1220Part0
import all Erdos699.EightSplit25PairsA

import all Erdos699.EightClips1304Rows
import all Erdos699.EightClips1403Rows
import all Erdos699.EightEarlyFlip2160Part0
import all Erdos699.EightFinePairRows
import all Erdos699.EightSplit25PairsB

/-!
# Unconditional small-prime bounds extracted from older placement arguments

The row certificates in the position-specific modules use only the size
of the row and an interval of fourteen consecutive terms. No hypothesis on
the positions of the peaks occurs in their edge theorems. We collect the
needed splits and use the same list for all nine new projections.
-/

@[expose] public section
namespace Erdos699.Peaks.ProjectedPowers
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

/-- Placement-independent upper-level cuts in the order (prime, prime, cap, cap). -/
def edges : List Fourteen.Edge := [
  (2,3,672875,711561),
  (2,3,565625,933135),
  (2,3,564875,934020),
  (2,3,633875,870494),
  (2,3,629375,887968),
  (2,3,885875,592715),
  (2,3,837875,677897),
  (2,3,966125,497157),
  (2,5,753928,730859),
  (2,5,625141,894023),
  (2,5,545736,943750),
  (2,5,588607,926685),
  (2,5,606277,916596),
  (2,5,706545,808347),
  (2,5,675621,856102),
  (2,5,655483,874445),
  (2,5,632344,889157),
  (2,5,659055,870873),
  (2,5,673942,861791),
  (2,5,697719,828159),
  (2,5,688053,849461),
  (2,5,696563,843840),
  (2,5,729987,756036),
  (2,5,897132,620988),
  (2,5,842735,686921),
  (2,5,786100,717125),
  (2,5,820112,704908),
  (2,5,827612,699956),
  (2,5,866225,660685),
  (2,5,859111,671882),
  (2,5,885112,639951),
  (2,5,946318,541748),
  (2,5,934578,570869),
  (2,5,918282,602996),
  (2,7,732125,686036),
  (2,7,629375,883444),
  (2,7,560375,967449),
  (2,7,726125,701392),
  (2,7,899907,649613),
  (2,7,972875,598834),
  (2,7,943625,637970),
  (3,5,748767,627337),
  (3,5,646646,779207),
  (3,5,577237,877889),
  (3,5,524661,943527),
  (3,5,497493,981714),
  (3,5,513126,968910),
  (3,5,554866,913469),
  (3,5,537799,928259),
  (3,5,617353,834559),
  (3,5,706579,713858),
  (3,5,891701,455919),
  (3,5,827434,539416),
  (3,7,958116,727642),
  (3,7,880267,909471),
  (3,7,878020,971622),
  (5,7,625112,755098),
  (5,7,463510,889167),
  (5,7,839555,617346),
  (5,7,736338,703496),
  (5,7,813875,647330),
  (5,7,911520,577300),
  (5,7,956067,541873),
  (3,5,598841,852278),
  (2,5,720274,782027),
  (2,5,842597,687059),
  (2,5,805112,713065),
  (2,3,834125,683510),
  (2,3,828105,700277),
  (2,5,865383,661527),
  (5,7,582698,812647),
  (2,7,878375,659589),
  (2,7,729125,693714),
  (5,7,698816,733655),
  (2,5,729884,756326),
  (5,7,771529,685762),
  (5,7,792455,674001),
  (2,7,750125,677741),
  (2,7,727625,697553),
  (2,5,839977,689788),
  (2,7,846125,673687),
  (2,7,858125,671470),
  (2,7,876125,660461),
  (5,7,370248,952424),
  (5,7,410978,930751),
  (5,7,443566,910321),
  (5,7,548887,855659),
  (3,5,799122,587959),
  (3,5,871347,491261),
  (3,5,847789,522654),
  (5,7,531125,877168),
  (5,7,528047,884942),
  (3,5,858418,513486),
  (3,5,852653,518548),
  (3,5,867327,506281),
  (3,5,863819,509789),
  (3,5,878297,476133),
  (3,5,920630,402597),
  (3,5,901961,442109),
  (3,7,885284,904454),
  (3,5,915919,422105),
  (3,7,934225,869999),
  (2,3,852875,675394),
  (2,3,623335,915382),
  (2,3,561716,940419),
  (2,7,971731,617730),
  (2,7,965220,629514),
  (2,7,950955,634989),
  (2,7,708125,859801),
  (3,5,573700,885496),
  (3,5,518844,963192),
  (3,5,509956,974611),
  (3,5,505212,979355),
  (3,5,492688,991051),
  (3,5,490127,993612),
  (3,7,874168,901392),
  (5,7,985548,524435),
  (5,7,980388,529595),
  (5,7,913275,567074),
  (5,7,905866,580360),
  (2,5,884375,641159),
  (2,5,857125,676715),
  (2,5,694765,848839),
  (2,5,544144,945342),
  (2,5,809886,704332),
  (2,3,792585,704835),
  (2,5,819049,699722),
  (2,3,827969,693316),
  (2,3,825963,701401),
  (2,5,852390,683037),
  (2,5,836603,693162),
  (2,5,834124,697453),
  (2,7,849204,672336),
  (2,7,856624,671674),
  (2,7,855874,671962),
  (3,5,867765,502295),
  (3,5,860789,512000),
  (3,5,863347,506635),
  (3,5,854449,514372),
  (5,7,570357,843232),
  (3,5,843706,525547),
  (3,5,862458,511480),
  (3,5,850238,519729)]

private theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n edges := by
  unfold edges
  refine Fourteen.holds_cons (Eight.SevenAtTwo.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.OnlyFour.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.WideFour.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixRight.Block1.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.VarSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.VarSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.VarThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Nine.PairBounds.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Nine.PairBounds.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Nine.PairBounds.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.TrimSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.EndSix.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.TrimSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixLeft.Block0.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FourthA.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.EndSix.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.TrimSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.WideFour.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixRight.Block2.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixRight.Block2.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerWest.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerNext.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Pair37.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerPairs.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Pair37.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Nine.PairBounds.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerEast.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixLeft.Block2.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixRight.Block3.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Nine.PairBounds.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Nine.TwoThree.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixLeft.Block1.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerEast.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.EndSix.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixRight.Block0.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1602.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixLeft.Block0.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.SixRight.Block0.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.LastSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.TrimSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerEast.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerEast.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerWest.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerWest.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerEast.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerCross.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerCross.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerPairs.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerWest.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Grid.StrongerPairs.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Pair37.verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.Sides1620.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.CommonPairs.r37 hn hn14
    Eight.CommonPairs.numeric37 Eight.CommonPairs.common37 915382 623335 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Flip0261.Part0.r1 hn hn14
    Eight.Flip0261.Part0.numeric1 Eight.Flip0261.Part0.common1 940419 561716 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Road2001.Part1.r12 hn hn14
    Eight.Road2001.Part1.numeric12 Eight.Road2001.Part1.common12 971731 617730 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Flip2170.Part0.r6 hn hn14
    Eight.Flip2170.Part0.numeric6 Eight.Flip2170.Part0.common6 965220 629514 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Product1220.Part0.r9 hn hn14
    Eight.Product1220.Part0.numeric9 Eight.Product1220.Part0.common9 950955 634989 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.VarSeven.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FlatSeven.r20 hn hn14
    Eight.FlatSeven.numeric20 Eight.FlatSeven.common20 963192 518844 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Joint35.r1872 hn hn14
    Eight.Joint35.numeric1872 Eight.Joint35.common1872 974611 509956 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Joint35.r1872 hn hn14
    Eight.Joint35.numeric1872 Eight.Joint35.common1872 979355 505212 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Joint35.r2067 hn hn14
    Eight.Joint35.numeric2067 Eight.Joint35.common2067 991051 492688 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Joint35.r2067 hn hn14
    Eight.Joint35.numeric2067 Eight.Joint35.common2067 993612 490127 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Road2120.Part2.r27 hn hn14
    Eight.Road2120.Part2.numeric27 Eight.Road2120.Part2.common27 901392 874168 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Flip4201.Part1.r17 hn hn14
    Eight.Flip4201.Part1.numeric17 Eight.Flip4201.Part1.common17 985548 524435 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Flip4201.Part1.r17 hn hn14
    Eight.Flip4201.Part1.numeric17 Eight.Flip4201.Part1.common17 980388 529595 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Flip4201.Part6.r82 hn hn14
    Eight.Flip4201.Part6.numeric82 Eight.Flip4201.Part6.common82 913275 567074 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.VarThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1430.r86 hn hn14
    Eight.Clips.For1430.numeric86 Eight.Clips.For1430.common86 857125 676715 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Split25.r2032 hn hn14
    Eight.Split25.numeric2032 Eight.Split25.common2032 694765 848839 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Eight.FlatThree.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1304.r78 hn hn14
    Eight.Clips.For1304.numeric78 Eight.Clips.For1304.common78 809886 704332 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Clips.For1304.r85 hn hn14
    Eight.Clips.For1304.numeric85 Eight.Clips.For1304.common85 704835 792585 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1304.r89 hn hn14
    Eight.Clips.For1304.numeric89 Eight.Clips.For1304.common89 819049 699722 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Clips.For1304.r97 hn hn14
    Eight.Clips.For1304.numeric97 Eight.Clips.For1304.common97 693316 827969 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.Flip2160.Part0.r9 hn hn14
    Eight.Flip2160.Part0.numeric9 Eight.Flip2160.Part0.common9 701401 825963 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Split25.r2019 hn hn14
    Eight.Split25.numeric2019 Eight.Split25.common2019 852390 683037 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Flip2160.Part0.r3 hn hn14
    Eight.Flip2160.Part0.numeric3 Eight.Flip2160.Part0.common3 836603 693162 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1403.r85 hn hn14
    Eight.Clips.For1403.numeric85 Eight.Clips.For1403.common85 834124 697453 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1304.r99 hn hn14
    Eight.Clips.For1304.numeric99 Eight.Clips.For1304.common99 849204 672336 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1430.r93 hn hn14
    Eight.Clips.For1430.numeric93 Eight.Clips.For1430.common93 856624 671674 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_pair Eight.Clips.For1430.r94 hn hn14
    Eight.Clips.For1430.numeric94 Eight.Clips.For1430.common94 855874 671962 (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FineRows.r40 hn hn14
    Eight.FineRows.numeric40 Eight.FineRows.common40 502295 867765 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FlatSeven.r34 hn hn14
    Eight.FlatSeven.numeric34 Eight.FlatSeven.common34 512000 860789 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FineRows.r10 hn hn14
    Eight.FineRows.numeric10 Eight.FineRows.common10 506635 863347 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FineRows.r26 hn hn14
    Eight.FineRows.numeric26 Eight.FineRows.common26 514372 854449 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Eight.Sides6012.pairs_verified hn hn14 _ (by decide +kernel)) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FineRows.r24 hn hn14
    Eight.FineRows.numeric24 Eight.FineRows.common24 525547 843706 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FineRows.r35 hn hn14
    Eight.FineRows.numeric35 Eight.FineRows.common35 511480 862458 (by decide +kernel))) ?_
  refine Fourteen.holds_cons (Fourteen.holds_swap (Fourteen.holds_pair Eight.FineRows.r30 hn hn14
    Eight.FineRows.numeric30 Eight.FineRows.common30 519729 850238 (by decide +kernel))) ?_
  exact Fourteen.holds_nil

private def reorder (e : Fourteen.Edge) : CapTree.Edge :=
  (e.1,e.2.2.1,e.2.1,e.2.2.2)

private theorem sum {n Z : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    (ps : List ℕ) (t : CapTree.Tree)
    (hc : CapTree.check (edges.map reorder) Z (CapTree.initial ps 1000000) t = true) :
    (ps.map (Fourteen.level 1000000 n)).sum ≤ Z := by
  have he : ∀ e ∈ edges.map reorder, CapTree.holds (Fourteen.level 1000000 n) e := by
    intro e h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact valid hn hn14 _ hr
  have hu : ∀ x ∈ CapTree.initial ps 1000000, Fourteen.level 1000000 n x.1 ≤ x.2 := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Fourteen.level_max hn14 _ _
  simpa only [CapTree.initial, List.map_map, Function.comp_def] using
    CapTree.check_sound he _ t hu hc

private theorem mono {n i p : ℕ} (hi : i ≤ 14) (hp : 0 < p) :
    levelAt i 1000000 n p ≤ Fourteen.level 1000000 n p := by
  apply Nat.clog_mono_right
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_right hp
  exact Finset.sup_le (fun s hs => Finset.le_sup
    (f := fun t => (n-t).factorization p) (Finset.range_mono hi hs))

private theorem down {n p : ℕ} (hp : 0 < p) :
    low 9 1000000 n p ≤ Fourteen.level 1000000 n p - 1 :=
  Nat.sub_le_sub_right (mono (by decide) hp) _

private def tree23 : CapTree.Tree :=
  (.split 0 (.split 2 (.split 104 .leaf .leaf) (.split 103 .leaf (.split 4 .leaf .leaf))) (.split 102 (.split 68 .leaf .leaf) (.split 5 .leaf (.split 7 .leaf .leaf))))

private theorem high23 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 2 + Fourteen.level 1000000 n 3 ≤ 1561716 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=1561716) hn hn14 [2,3] tree23 (by decide +kernel)

private def tree25 : CapTree.Tree :=
  (.split 19 (.split 15 (.split 12 (.split 123 .leaf (.split 11 .leaf .leaf)) (.split 9 .leaf (.split 16 .leaf .leaf))) (.split 14 (.split 17 .leaf (.split 18 .leaf .leaf)) (.split 122 (.split 20 .leaf .leaf) (.split 21 .leaf .leaf)))) (.split 121 (.split 25 (.split 13 .leaf (.split 74 .leaf .leaf)) (.split 27 .leaf (.split 65 .leaf .leaf))) (.split 23 (.split 28 .leaf (.split 120 .leaf .leaf)) (.split 32 (.split 33 .leaf .leaf) (.split 31 .leaf .leaf)))))

private theorem high25 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 2 + Fourteen.level 1000000 n 5 ≤ 1545402 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=1545402) hn hn14 [2,5] tree25 (by decide +kernel)

private def tree27 : CapTree.Tree :=
  (.split 38 (.split 35 (.split 36 .leaf .leaf) (.split 108 .leaf (.split 78 .leaf .leaf))) (.split 106 (.split 107 .leaf .leaf) (.split 105 .leaf (.split 39 .leaf .leaf))))

private theorem high27 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 2 + Fourteen.level 1000000 n 7 ≤ 1601245 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=1601245) hn hn14 [2,7] tree27 (by decide +kernel)

private def tree35 : CapTree.Tree :=
  (.split 48 (.split 112 (.split 113 (.split 114 .leaf .leaf) (.split 45 .leaf .leaf)) (.split 46 (.split 111 .leaf .leaf) (.split 110 .leaf (.split 44 .leaf .leaf)))) (.split 42 (.split 109 (.split 47 .leaf .leaf) (.split 63 .leaf (.split 49 .leaf .leaf))) (.split 41 (.split 50 .leaf .leaf) (.split 87 .leaf (.split 96 .leaf .leaf)))))

private theorem high35 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 3 + Fourteen.level 1000000 n 5 ≤ 1490127 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=1490127) hn hn14 [3,5] tree35 (by decide +kernel)

private def tree37 : CapTree.Tree :=
  (.split 115 .leaf (.split 101 .leaf .leaf))

private theorem high37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 3 + Fourteen.level 1000000 n 7 ≤ 1874168 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=1874168) hn hn14 [3,7] tree37 (by decide +kernel)

private def tree57 : CapTree.Tree :=
  (.split 58 (.split 56 (.split 57 .leaf .leaf) (.split 59 .leaf (.split 76 .leaf .leaf))) (.split 62 (.split 119 .leaf (.split 118 .leaf .leaf)) (.split 117 .leaf (.split 116 .leaf .leaf))))

private theorem high57 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 5 + Fourteen.level 1000000 n 7 ≤ 1524435 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=1524435) hn hn14 [5,7] tree57 (by decide +kernel)

private def tree235 : CapTree.Tree :=
  (.split 0 (.split 41 (.split 42 (.split 43 (.split 10 .leaf .leaf) .leaf) .leaf) (.split 51 .leaf .leaf)) (.split 8 (.split 63 (.split 9 .leaf (.split 13 .leaf .leaf)) (.split 42 (.split 64 .leaf .leaf) (.split 22 .leaf .leaf))) (.split 5 (.split 126 (.split 25 .leaf (.split 125 .leaf (.split 124 (.split 66 .leaf .leaf) .leaf))) (.split 6 (.split 125 .leaf (.split 127 (.split 128 .leaf .leaf) (.split 67 .leaf .leaf))) (.split 69 (.split 24 .leaf .leaf) .leaf))) (.split 23 .leaf .leaf))))

private theorem high235 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 2 + Fourteen.level 1000000 n 3 + Fourteen.level 1000000 n 5 ≤ 2230520 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=2230520) hn hn14 [2,3,5] tree235 (by decide +kernel)

private def tree257 : CapTree.Tree :=
  (.split 56 (.split 34 (.split 57 .leaf (.split 70 .leaf .leaf)) (.split 31 (.split 71 .leaf (.split 32 (.split 33 .leaf .leaf) .leaf)) (.split 38 .leaf .leaf))) (.split 8 (.split 58 (.split 59 (.split 72 (.split 73 .leaf .leaf) .leaf) (.split 74 (.split 60 (.split 75 .leaf (.split 64 (.split 76 .leaf .leaf) .leaf)) (.split 13 .leaf .leaf)) (.split 34 .leaf .leaf))) (.split 9 (.split 10 .leaf .leaf) (.split 13 (.split 14 .leaf .leaf) .leaf))) (.split 77 (.split 78 (.split 73 .leaf .leaf) .leaf) (.split 23 (.split 126 (.split 25 .leaf (.split 124 .leaf .leaf)) (.split 69 (.split 24 (.split 130 (.split 131 .leaf .leaf) (.split 79 .leaf .leaf)) (.split 29 (.split 132 (.split 80 .leaf .leaf) (.split 129 .leaf (.split 121 (.split 134 .leaf (.split 133 .leaf .leaf)) .leaf))) (.split 132 .leaf .leaf))) (.split 82 (.split 132 .leaf .leaf) (.split 120 .leaf .leaf)))) (.split 31 (.split 38 .leaf (.split 32 .leaf .leaf)) (.split 38 .leaf .leaf))))))

private theorem high257 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 2 + Fourteen.level 1000000 n 5 + Fourteen.level 1000000 n 7 ≤ 2211836 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=2211836) hn hn14 [2,5,7] tree257 (by decide +kernel)

private def tree357 : CapTree.Tree :=
  (.split 41 (.split 56 (.split 57 .leaf .leaf) (.split 42 (.split 58 .leaf .leaf) (.split 50 .leaf .leaf))) (.split 51 (.split 57 (.split 83 .leaf (.split 84 .leaf (.split 115 (.split 85 .leaf .leaf) .leaf))) (.split 52 (.split 70 (.split 86 (.split 90 .leaf .leaf) (.split 139 .leaf .leaf)) (.split 87 .leaf .leaf)) (.split 88 (.split 138 (.split 140 (.split 90 (.split 91 .leaf .leaf) .leaf) (.split 142 (.split 89 .leaf .leaf) .leaf)) (.split 137 (.split 136 (.split 92 .leaf .leaf) (.split 141 .leaf .leaf)) (.split 135 .leaf .leaf))) (.split 96 .leaf .leaf)))) (.split 115 (.split 83 .leaf (.split 84 .leaf .leaf)) (.split 53 (.split 97 (.split 98 .leaf (.split 100 .leaf .leaf)) .leaf) .leaf))))

private theorem high357 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.level 1000000 n 3 + Fourteen.level 1000000 n 5 + Fourteen.level 1000000 n 7 ≤ 2263994 := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc] using sum (Z:=2263994) hn hn14 [3,5,7] tree357 (by decide +kernel)

theorem pair_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).a + (levels n).b ≤ 1561714 ∧
    (levels n).a + (levels n).c ≤ 1545400 ∧
    (levels n).a + (levels n).d ≤ 1601243 ∧
    (levels n).b + (levels n).c ≤ 1490125 ∧
    (levels n).b + (levels n).d ≤ 1874166 ∧
    (levels n).c + (levels n).d ≤ 1524433 := by
  have hn14 : 14 ≤ n := by omega
  have hn := Eight.large hij hj hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht := high23 hn hn14
    have h2 := down (n:=n) (by decide : 0 < 2)
    have u2 := Fourteen.level_max hn14 1000000 2
    have h3 := down (n:=n) (by decide : 0 < 3)
    have u3 := Fourteen.level_max hn14 1000000 3
    clear hn
    simp only [levels, Quad.pack]
    omega
  · have ht := high25 hn hn14
    have h2 := down (n:=n) (by decide : 0 < 2)
    have u2 := Fourteen.level_max hn14 1000000 2
    have h5 := down (n:=n) (by decide : 0 < 5)
    have u5 := Fourteen.level_max hn14 1000000 5
    clear hn
    simp only [levels, Quad.pack]
    omega
  · have ht := high27 hn hn14
    have h2 := down (n:=n) (by decide : 0 < 2)
    have u2 := Fourteen.level_max hn14 1000000 2
    have h7 := down (n:=n) (by decide : 0 < 7)
    have u7 := Fourteen.level_max hn14 1000000 7
    clear hn
    simp only [levels, Quad.pack]
    omega
  · have ht := high35 hn hn14
    have h3 := down (n:=n) (by decide : 0 < 3)
    have u3 := Fourteen.level_max hn14 1000000 3
    have h5 := down (n:=n) (by decide : 0 < 5)
    have u5 := Fourteen.level_max hn14 1000000 5
    clear hn
    simp only [levels, Quad.pack]
    omega
  · have ht := high37 hn hn14
    have h3 := down (n:=n) (by decide : 0 < 3)
    have u3 := Fourteen.level_max hn14 1000000 3
    have h7 := down (n:=n) (by decide : 0 < 7)
    have u7 := Fourteen.level_max hn14 1000000 7
    clear hn
    simp only [levels, Quad.pack]
    omega
  · have ht := high57 hn hn14
    have h5 := down (n:=n) (by decide : 0 < 5)
    have u5 := Fourteen.level_max hn14 1000000 5
    have h7 := down (n:=n) (by decide : 0 < 7)
    have u7 := Fourteen.level_max hn14 1000000 7
    clear hn
    simp only [levels, Quad.pack]
    omega

/-- Combining separate three-prime cuts at the leaves recovers a sharper
bound even for the pair 3,7 where the two-prime comparison is weak. -/
theorem triple237 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    (levels n).a + (levels n).b + (levels n).d ≤ 2411613 := by
  have hn9 := (by decide : 9 ≤ 14).trans hn14
  have hm (p : ℕ) : low 9 1000000 n p ≤ 1000000 :=
    (Nat.sub_le _ _).trans (Nine.level_max hn9 _ _)
  have h2 := hm 2
  have h3 := hm 3
  have h7 := hm 7
  simp only [levels, Quad.pack]
  have he0 : Fourteen.holds n (2,3,672875,711561) :=
    Eight.SevenAtTwo.pairs_verified hn hn14 _ (by decide +kernel)
  have hs0 : low 9 1000000 n 2 ≤ 672875 ∨ low 9 1000000 n 3 ≤ 711561 :=
    he0.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
  clear he0
  rcases hs0 with hsplit0 | hsplit0
  · have he1 : Fourteen.holds n (3,7,958116,727642) :=
      Eight.Pair37.verified hn hn14 _ (by decide +kernel)
    have hs1 : low 9 1000000 n 3 ≤ 958116 ∨ low 9 1000000 n 7 ≤ 727642 :=
      he1.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
    clear he1
    rcases hs1 with hsplit1 | hsplit1
    · have he2 : Fourteen.holds n (3,7,880267,909471) :=
        Eight.Grid.StrongerPairs.verified hn hn14 _ (by decide +kernel)
      have hs2 : low 9 1000000 n 3 ≤ 880267 ∨ low 9 1000000 n 7 ≤ 909471 :=
        he2.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
      clear he2
      rcases hs2 with hsplit2 | hsplit2
      · have he3 : Fourteen.holds n (2,7,629375,883444) :=
          Eight.FourthA.pairs_verified hn hn14 _ (by decide +kernel)
        have hs3 : low 9 1000000 n 2 ≤ 629375 ∨ low 9 1000000 n 7 ≤ 883444 :=
          he3.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
        clear he3
        rcases hs3 with hsplit3 | hsplit3
        · have he4 : Fourteen.holds n (2,7,560375,967449) :=
            Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)
          have hs4 : low 9 1000000 n 2 ≤ 560375 ∨ low 9 1000000 n 7 ≤ 967449 :=
            he4.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
          clear he4
          rcases hs4 with hsplit4 | hsplit4
          · have he5 : Fourteen.holds n (3,7,878020,971622) :=
              Eight.Pair37.verified hn hn14 _ (by decide +kernel)
            have hs5 : low 9 1000000 n 3 ≤ 878020 ∨ low 9 1000000 n 7 ≤ 971622 :=
              he5.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
            clear he5
            rcases hs5 with hsplit5 | hsplit5
            · have hcut := Eight.Grid.StrongerFourth.cut5 hn hn9
              simp only [Eight.Grid.Cut.holds, levels, Quad.pack] at hcut
              clear hn
              omega
            · have hcut := Eight.Grid.StrongerThird.cut17 hn hn9
              simp only [Eight.Grid.Cut.holds, levels, Quad.pack] at hcut
              clear hn
              omega
          · have hcut := Gain.cut84_holds hn hn9
            simp only [Gain.cut84, Combine.Row.holds, Combine.Row.value, levels, Quad.pack,
              one_mul, zero_mul, min_self, Nat.add_zero] at hcut
            clear hn
            omega
        · have hcut := Gain.cut96_holds hn hn9
          simp only [Gain.cut96, Combine.Row.holds, Combine.Row.value, levels, Quad.pack,
            one_mul, zero_mul, min_self, Nat.add_zero] at hcut
          clear hn
          omega
      · have he3 : Fourteen.holds n (2,3,633875,870494) :=
          Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)
        have hs3 : low 9 1000000 n 2 ≤ 633875 ∨ low 9 1000000 n 3 ≤ 870494 :=
          he3.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
        clear he3
        rcases hs3 with hsplit3 | hsplit3
        · have he4 : Fourteen.holds n (2,3,565625,933135) :=
            Eight.LastFive.Small.pairs_verified hn hn14 _ (by decide +kernel)
          have hs4 : low 9 1000000 n 2 ≤ 565625 ∨ low 9 1000000 n 3 ≤ 933135 :=
            he4.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
          clear he4
          rcases hs4 with hsplit4 | hsplit4
          · have hcut := Gain.cut3_holds hn hn9
            simp only [Gain.cut3, Combine.Row.holds, Combine.Row.value, levels, Quad.pack,
              one_mul, zero_mul, min_self, Nat.add_zero] at hcut
            clear hn
            omega
          · have hcut := Gain.cut1_holds hn hn9
            simp only [Gain.cut1, Combine.Row.holds, Combine.Row.value, levels, Quad.pack,
              one_mul, zero_mul, min_self, Nat.add_zero] at hcut
            clear hn
            omega
        · have hcut := Gain.cut96_holds hn hn9
          simp only [Gain.cut96, Combine.Row.holds, Combine.Row.value, levels, Quad.pack,
            one_mul, zero_mul, min_self, Nat.add_zero] at hcut
          clear hn
          omega
    · clear hn
      omega
  · have he1 : Fourteen.holds n (2,7,732125,686036) :=
      Eight.SixLeft.Block0.pairs_verified hn hn14 _ (by decide +kernel)
    have hs1 : low 9 1000000 n 2 ≤ 732125 ∨ low 9 1000000 n 7 ≤ 686036 :=
      he1.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
    clear he1
    rcases hs1 with hsplit1 | hsplit1
    · have he2 : Fourteen.holds n (2,7,629375,883444) :=
        Eight.FourthA.pairs_verified hn hn14 _ (by decide +kernel)
      have hs2 : low 9 1000000 n 2 ≤ 629375 ∨ low 9 1000000 n 7 ≤ 883444 :=
        he2.imp ((Envelope.compare (by decide)).trans ·) ((Envelope.compare (by decide)).trans ·)
      clear he2
      rcases hs2 with hsplit2 | hsplit2
      · clear hn
        omega
      · clear hn
        omega
    · clear hn
      omega

theorem triple_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).a + (levels n).b + (levels n).c ≤ 2230517 ∧
    (levels n).a + (levels n).b + (levels n).d ≤ 2411613 ∧
    (levels n).a + (levels n).c + (levels n).d ≤ 2211833 ∧
    (levels n).b + (levels n).c + (levels n).d ≤ 2263991 := by
  have hn14 : 14 ≤ n := by omega
  have hn := Eight.large hij hj hbad
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := high235 hn hn14
    have h2 := down (n:=n) (by decide : 0 < 2)
    have u2 := Fourteen.level_max hn14 1000000 2
    have h3 := down (n:=n) (by decide : 0 < 3)
    have u3 := Fourteen.level_max hn14 1000000 3
    have h5 := down (n:=n) (by decide : 0 < 5)
    have u5 := Fourteen.level_max hn14 1000000 5
    clear hn
    simp only [levels, Quad.pack]
    omega
  · exact triple237 hn hn14
  · have ht := high257 hn hn14
    have h2 := down (n:=n) (by decide : 0 < 2)
    have u2 := Fourteen.level_max hn14 1000000 2
    have h5 := down (n:=n) (by decide : 0 < 5)
    have u5 := Fourteen.level_max hn14 1000000 5
    have h7 := down (n:=n) (by decide : 0 < 7)
    have u7 := Fourteen.level_max hn14 1000000 7
    clear hn
    simp only [levels, Quad.pack]
    omega
  · have ht := high357 hn hn14
    have h3 := down (n:=n) (by decide : 0 < 3)
    have u3 := Fourteen.level_max hn14 1000000 3
    have h5 := down (n:=n) (by decide : 0 < 5)
    have u5 := Fourteen.level_max hn14 1000000 5
    have h7 := down (n:=n) (by decide : 0 < 7)
    have u7 := Fourteen.level_max hn14 1000000 7
    clear hn
    simp only [levels, Quad.pack]
    omega

private theorem row_large {n k : ℕ} (hk : 4 ≤ k) (hn : 2^k ≤ n) : 14 ≤ n :=
  (show 14 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans hn)

/-- Keep the disjunction before taking sums. Every cut transfers to every
shorter window, without any restriction on the placement of the peaks. -/
theorem window_cut {n w p q a b : ℕ} (hn : 2^100000000 ≤ n) (hw : w ≤ 14)
    (he : (p,q,a,b) ∈ edges) :
    low w 1000000 n p ≤ a - 1 ∨ low w 1000000 n q ≤ b - 1 := by
  have hn14 := row_large (k:=100000000) (by decide) hn
  have hpq : ∀ e ∈ edges, 0 < e.1 ∧ 0 < e.2.1 := by decide +kernel
  obtain ⟨hp,hq⟩ := hpq _ he
  rcases valid hn hn14 _ he with h | h
  · exact .inl (Nat.sub_le_sub_right ((mono hw hp).trans h) 1)
  · exact .inr (Nat.sub_le_sub_right ((mono hw hq).trans h) 1)

/-- The cut used for 1602 excludes the old interpolation test profile
in every placement, including 2015, 5102 and 1025. -/
theorem cut35_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).b ≤ 706578 ∨ (levels n).c ≤ 713857 :=
  window_cut (Eight.large hij hj hbad) (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,706579,713858) ∈ edges)

/-- A position-independent cap on the entire mass at index six. -/
theorem six_mass {n : ℕ} (hn : 2^100000000 ≤ n) :
    mass n 6 ^ 1000000 ≤ n ^ 2230520 := by
  have hn14 := row_large (k:=100000000) (by decide) hn
  have hu := high235 hn hn14
  clear hn
  have h (p : ℕ) (hp : 0 < p) : top n 6 p ^ 1000000 ≤ n ^ Fourteen.level 1000000 n p :=
    (Nat.le_pow_clog (by omega : 1 < n) _).trans
      (Nat.pow_le_pow_right (by omega) (mono (i:=6) (by decide) hp))
  rw [mass, show indices 6 = {2,3,5} by decide +kernel]
  simp only [Finset.prod_insert (by decide : 2 ∉ ({3,5} : Finset ℕ)),
    Finset.prod_insert (by decide : 3 ∉ ({5} : Finset ℕ)), Finset.prod_singleton,
    ← mul_assoc, mul_pow]
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) hu)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (h 2 (by decide)) (h 3 (by decide))) (h 5 (by decide))


end Erdos699.Peaks.ProjectedPowers
