module

public import Erdos699.FourteenEdgeLink
public import Erdos699.FourteenEdgeRows6
public import Erdos699.FourteenGcd16_16_19
public import Erdos699.FourteenGcd1_2_2
public import Erdos699.FourteenGcd3_4_9
public import Erdos699.FourteenGcd3_7_7
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd5_6_15
public import Erdos699.FourteenGcd5_8_10
public import Erdos699.FourteenGcd6_18_23
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.FourteenGcd7_10_16
public import Erdos699.FourteenGcd7_7_24
public import Erdos699.FourteenGcd8_15_21
public import Erdos699.FourteenGcd9_10_30
public import Erdos699.FourteenGcd9_14_27

/-!
# Edge bounds 151–180
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

set_option exponentiation.threshold 1000000

private theorem edge151 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,779090,924328) :=
  holds_pair r151 hn hn14 numeric151 (common_from r151.seed Factors.f19_16_16 (by decide +kernel))
    779090 924328 (by decide +kernel)

private theorem edge152 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,766090,897903) :=
  holds_pair r152 hn hn14 numeric152 (common_from r152.seed Factors.f3_11_9 (by decide +kernel))
    766090 897903 (by decide +kernel)

private theorem edge153 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,794090,902753) :=
  holds_pair r153 hn hn14 numeric153 (common_from r153.seed Factors.f19_16_16 (by decide +kernel))
    794090 902753 (by decide +kernel)

private theorem edge154 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,436090,877927) :=
  holds_pair r154 hn hn14 numeric154 (common_from r154.seed Factors.f7_24_7 (by decide +kernel))
    436090 877927 (by decide +kernel)

private theorem edge155 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,892090,943313) :=
  holds_swap (holds_pair r155 hn hn14 numeric155 (common_from r155.seed Factors.f3_7_7 (by decide +kernel))
    943313 892090 (by decide +kernel))

private theorem edge156 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,889090,943504) :=
  holds_swap (holds_pair r156 hn hn14 numeric156 (common_from r156.seed Factors.f3_7_7 (by decide +kernel))
    943504 889090 (by decide +kernel))

private theorem edge157 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,882090,946849) :=
  holds_swap (holds_pair r157 hn hn14 numeric157 (common_from r157.seed Factors.f3_7_7 (by decide +kernel))
    946849 882090 (by decide +kernel))

private theorem edge158 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,782090,911782) :=
  holds_pair r158 hn hn14 numeric158 (common_from r158.seed Factors.f19_16_16 (by decide +kernel))
    782090 911782 (by decide +kernel)

private theorem edge159 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,756090,915234) :=
  holds_pair r159 hn hn14 numeric159 (common_from r159.seed Factors.f6_23_18 (by decide +kernel))
    756090 915234 (by decide +kernel)

private theorem edge160 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,431090,919467) :=
  holds_pair r160 hn hn14 numeric160 (common_one r160.seed rfl)
    431090 919467 (by decide +kernel)

private theorem edge161 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,758090,909276) :=
  holds_pair r161 hn hn14 numeric161 (common_from r161.seed Factors.f6_23_18 (by decide +kernel))
    758090 909276 (by decide +kernel)

private theorem edge162 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (5,11,768090,890230) :=
  holds_pair r162 hn hn14 numeric162 (common_from r162.seed Factors.f3_11_9 (by decide +kernel))
    768090 890230 (by decide +kernel)

private theorem edge163 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (11,13,890090,943440) :=
  holds_swap (holds_pair r163 hn hn14 numeric163 (common_from r163.seed Factors.f3_7_7 (by decide +kernel))
    943440 890090 (by decide +kernel))

private theorem edge164 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,11,787090,903611) :=
  holds_pair r164 hn hn14 numeric164 (common_from r164.seed Factors.f19_16_16 (by decide +kernel))
    787090 903611 (by decide +kernel)

private theorem edge165 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,795090,732349) :=
  holds_pair r165 hn hn14 numeric165 (common_from r165.seed Factors.f6_19_21 (by decide +kernel))
    795090 732349 (by decide +kernel)

private theorem edge166 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,801090,730329) :=
  holds_pair r166 hn hn14 numeric166 (common_from r166.seed Factors.f6_19_21 (by decide +kernel))
    801090 730329 (by decide +kernel)

private theorem edge167 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,460090,854144) :=
  holds_pair r167 hn hn14 numeric167 (common_from r167.seed Factors.f9_30_10 (by decide +kernel))
    460090 854144 (by decide +kernel)

private theorem edge168 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,7,847090,680542) :=
  holds_pair r168 hn hn14 numeric168 (common_from r168.seed Factors.f5_8_10 (by decide +kernel))
    847090 680542 (by decide +kernel)

private theorem edge169 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,519090,808427) :=
  holds_pair r169 hn hn14 numeric169 (common_from r169.seed Factors.f5_15_6 (by decide +kernel))
    519090 808427 (by decide +kernel)

private theorem edge170 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,522090,799165) :=
  holds_pair r170 hn hn14 numeric170 (common_from r170.seed Factors.f3_9_4 (by decide +kernel))
    522090 799165 (by decide +kernel)

private theorem edge171 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,544090,757564) :=
  holds_pair r171 hn hn14 numeric171 (common_from r171.seed Factors.f9_27_14 (by decide +kernel))
    544090 757564 (by decide +kernel)

private theorem edge172 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,5,839090,704099) :=
  holds_pair r172 hn hn14 numeric172 (common_from r172.seed Factors.f3_9_11 (by decide +kernel))
    839090 704099 (by decide +kernel)

private theorem edge173 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,606090,727905) :=
  holds_pair r173 hn hn14 numeric173 (common_one r173.seed rfl)
    606090 727905 (by decide +kernel)

private theorem edge174 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,876090,952588) :=
  holds_pair r174 hn hn14 numeric174 (common_from r174.seed Factors.f7_16_10 (by decide +kernel))
    876090 952588 (by decide +kernel)

private theorem edge175 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,628090,680954) :=
  holds_pair r175 hn hn14 numeric175 (common_from r175.seed Factors.f8_21_15 (by decide +kernel))
    628090 680954 (by decide +kernel)

private theorem edge176 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,13,914090,891321) :=
  holds_pair r176 hn hn14 numeric176 (common_from r176.seed Factors.f5_10_8 (by decide +kernel))
    914090 891321 (by decide +kernel)

private theorem edge177 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (2,3,708090,716076) :=
  holds_swap (holds_pair r177 hn hn14 numeric177 (common_from r177.seed Factors.f1_2_2 (by decide +kernel))
    716076 708090 (by decide +kernel))

private theorem edge178 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,5,735090,735728) :=
  holds_swap (holds_pair r178 hn hn14 numeric178 (common_one r178.seed rfl)
    735728 735090 (by decide +kernel))

private theorem edge179 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,11,673090,598803) :=
  holds_pair r179 hn hn14 numeric179 (common_from r179.seed Factors.f3_7_7 (by decide +kernel))
    673090 598803 (by decide +kernel)

private theorem edge180 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    holds n (3,13,787090,787170) :=
  holds_swap (holds_pair r180 hn hn14 numeric180 (common_one r180.seed rfl)
    787170 787090 (by decide +kernel))

theorem block6 {n : ℕ} (hn : 2^50000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n [
  (2,11,779090,924328),
  (5,11,766090,897903),
  (2,11,794090,902753),
  (3,11,436090,877927),
  (11,13,892090,943313),
  (11,13,889090,943504),
  (11,13,882090,946849),
  (2,11,782090,911782),
  (5,11,756090,915234),
  (3,11,431090,919467),
  (5,11,758090,909276),
  (5,11,768090,890230),
  (11,13,890090,943440),
  (2,11,787090,903611),
  (2,5,795090,732349),
  (2,5,801090,730329),
  (3,11,460090,854144),
  (2,7,847090,680542),
  (3,11,519090,808427),
  (3,11,522090,799165),
  (3,11,544090,757564),
  (2,5,839090,704099),
  (3,11,606090,727905),
  (2,13,876090,952588),
  (3,11,628090,680954),
  (2,13,914090,891321),
  (2,3,708090,716076),
  (3,5,735090,735728),
  (3,11,673090,598803),
  (3,13,787090,787170)] :=
  (holds_cons (edge151 hn hn14)
    (holds_cons (edge152 hn hn14)
    (holds_cons (edge153 hn hn14)
    (holds_cons (edge154 hn hn14)
    (holds_cons (edge155 hn hn14)
    (holds_cons (edge156 hn hn14)
    (holds_cons (edge157 hn hn14)
    (holds_cons (edge158 hn hn14)
    (holds_cons (edge159 hn hn14)
    (holds_cons (edge160 hn hn14)
    (holds_cons (edge161 hn hn14)
    (holds_cons (edge162 hn hn14)
    (holds_cons (edge163 hn hn14)
    (holds_cons (edge164 hn hn14)
    (holds_cons (edge165 hn hn14)
    (holds_cons (edge166 hn hn14)
    (holds_cons (edge167 hn hn14)
    (holds_cons (edge168 hn hn14)
    (holds_cons (edge169 hn hn14)
    (holds_cons (edge170 hn hn14)
    (holds_cons (edge171 hn hn14)
    (holds_cons (edge172 hn hn14)
    (holds_cons (edge173 hn hn14)
    (holds_cons (edge174 hn hn14)
    (holds_cons (edge175 hn hn14)
    (holds_cons (edge176 hn hn14)
    (holds_cons (edge177 hn hn14)
    (holds_cons (edge178 hn hn14)
    (holds_cons (edge179 hn hn14)
    (holds_cons (edge180 hn hn14)
    holds_nil))))))))))))))))))))))))))))))

end Erdos699.Peaks.Fourteen.Rows
