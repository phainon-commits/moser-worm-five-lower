import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0848B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-716963693190158)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (848,2306,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-8423000957989776,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8912082510034986),(1359848396685639,2719696793371278),(-2152720621883098,-1072202587765560)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (848,2337,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨30464681755754240,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨41592912282173696,[2, 1, 3, 4, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (848,2428,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,73395216677295070),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,73395216677295070),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8745427526400083),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LLL : Box := [(73100456770960552,73395216677295070),(346195509989891795,346416579919642684),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8745427526400083),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit

def boxR03LLR : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8745427526400083),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LLRL : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-2039772595028460),(-8879972565267777,-8745427526400083),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := by decide +kernel

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit

def boxR03LLRR : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2039772595028460,-1359848396685640),(-8879972565267777,-8745427526400083),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := by decide +kernel

theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 5 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,73395216677295070),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,73395216677295070),(346195509989891795,346416579919642684),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨18788132835621120,[0, 6, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨53269461202306816,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit

def boxR03LRR : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LRRL : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-2039772595028460),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LRRL : EfficientHigh.check ruleR03LRRL boxR03LRRL = true := by decide +kernel

theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRL boxR03LRRL).symm.trans geometryR03LRRL) hit

def boxR03LRRR : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2039772595028460,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LRRRL : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,339962099171409),(-7534522176590841,-7399977137723148),(-2039772595028460,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03LRRRLL : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,339962099171409),(-7534522176590841,-7399977137723148),(-2039772595028460,-1699810495857050),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LRRRLL : EfficientHigh.check ruleR03LRRRLL boxR03LRRRLL = true := by decide +kernel

theorem areaR03LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRLL boxR03LRRRLL).symm.trans geometryR03LRRRLL) hit

def boxR03LRRRLR : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(0,339962099171409),(-7534522176590841,-7399977137723148),(-1699810495857050,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LRRRLR : EfficientHigh.check ruleR03LRRRLR boxR03LRRRLR = true := by decide +kernel

theorem areaR03LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRLR boxR03LRRRLR).symm.trans geometryR03LRRRLR) hit

theorem areaR03LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRRL 5 hit with left | right
  · exact areaR03LRRRLL p w left
  · exact areaR03LRRRLR p w right

def boxR03LRRRR : Box := [(73100456770960552,73395216677295070),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(339962099171409,679924198342819),(-7534522176590841,-7399977137723148),(-2039772595028460,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LRRRR : EfficientHigh.check ruleR03LRRRR boxR03LRRRR = true := by decide +kernel

theorem areaR03LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRR boxR03LRRRR).symm.trans geometryR03LRRRR) hit

theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRR 3 hit with left | right
  · exact areaR03LRRRL p w left
  · exact areaR03LRRRR p w right

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 5 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73395216677295070,73689976583629588),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(73395216677295070,73689976583629588),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8879972565267777,-8745427526400083),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(73395216677295070,73689976583629588),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8745427526400083,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨18855481963147264,[0, 6, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨53202112074780672,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (848,2818,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨67102552974984192,[6, 2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨4955041062943744,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RLLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(2039772595028458,2379734694199868),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := by decide +kernel

theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit

def boxR04RLLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(2039772595028458,2379734694199868),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04RLLR : EfficientHigh.check ruleR04RLLR boxR04RLLR = true := by decide +kernel

theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLR boxR04RLLR).symm.trans geometryR04RLLR) hit

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 2 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨67102552974984192,[6, 2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨4955041062943744,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨67102552974984192,[6, 2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨4955041062943744,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (848,2920,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-8341792409797002),(-1359848396685640,-679924198342820),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-8476337448664696),(-1359848396685640,-679924198342820),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-8476337448664696),(-1359848396685640,-679924198342820),(-9956332876209325,-9821787837341632),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-8476337448664696),(-1359848396685640,-679924198342820),(-9821787837341632,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(71921417145622478,72510936958291515),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-8476337448664696),(-1359848396685640,-679924198342820),(-9821787837341632,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit

def boxR05LRR : Box := [(72510936958291515,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-8476337448664696),(-1359848396685640,-679924198342820),(-9821787837341632,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,1359848396685639),(-8476337448664696,-8341792409797002),(-1359848396685640,-679924198342820),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (848,2987,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-8498414994757991,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (848,3052,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨28037080199159808,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨44020513838768128,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (848,3122,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨25154175390170368,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨46903418647757568,[2, 1, 3, 8, 4, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (848,3180,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68973818082277294,69563337894946331),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-7534522176590841),(-849905247928525,-679924198342820),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-7534522176590841),(-849905247928525,-679924198342820),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-7534522176590841),(-849905247928525,-764914723135673),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨34407411658116608,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5385322583009792,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨32264859796801536,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4079545190056917,4164535714849769),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09LRLL : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4079545190056917,4164535714849769),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9687242798473938,-9149062643003164),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLL : EfficientHigh.check ruleR09LRLL boxR09LRLL = true := by decide +kernel

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLL boxR09LRLL).symm.trans geometryR09LRLL) hit

def boxR09LRLR : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4079545190056917,4164535714849769),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9149062643003164,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := by decide +kernel

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 6 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4164535714849769,4249526239642621),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09LRRL : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4164535714849769,4249526239642621),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9687242798473938,-9149062643003164),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LRRL : EfficientHigh.check ruleR09LRRL boxR09LRRL = true := by decide +kernel

theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRL boxR09LRRL).symm.trans geometryR09LRRL) hit

def boxR09LRRR : Box := [(68973818082277294,69563337894946331),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(4164535714849769,4249526239642621),(-8610882487532389,-7534522176590841),(-764914723135673,-679924198342820),(-9149062643003164,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LRRR : EfficientHigh.check ruleR09LRRR boxR09LRRR = true := by decide +kernel

theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRR boxR09LRRR).symm.trans geometryR09LRRR) hit

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 6 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(68973818082277294,69563337894946331),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-7534522176590841),(-849905247928525,-679924198342820),(-9687242798473938,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨34407411658116608,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5385322583009792,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨32264859796801536,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (848,3430,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,-339962099171410),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨37049966420815872,[6, 2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨35007627617112064,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,73689976583629588),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(73100456770960552,73689976583629588),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(73100456770960552,73689976583629588),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4419507289228326,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨37049966420815872,[6, 2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨35007627617112064,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73689976583629588,74279496396298625),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨37049966420815872,[6, 2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨35007627617112064,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (848,3499,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8072702332061615),(-1019886297514230,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8072702332061615),(-1019886297514230,-849905247928525),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨56528383544389120,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨15529210493538816,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8072702332061615),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8072702332061615),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8341792409797002),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8341792409797002),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8341792409797002),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLLRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLLRLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-849905247928525,-764914723135673),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLLRLL : FullHigh.Rule := .corner [⟨⟨16181045925166080,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨55876548112761856,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RLLRLL : EfficientHigh.check ruleR11RLLRLL boxR11RLLRLL = true := by decide +kernel

theorem areaR11RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLL boxR11RLLRLL).symm.trans geometryR11RLLRLL) hit

def boxR11RLLRLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLLRLRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLLRLRLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def boxR11RLLRLRLLL : Box := [(73100456770960552,73689976583629588),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11RLLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLLRLRLLL : EfficientHigh.check ruleR11RLLRLRLLL boxR11RLLRLRLLL = true := by decide +kernel

theorem areaR11RLLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLLL boxR11RLLRLRLLL).symm.trans geometryR11RLLRLRLLL) hit

def boxR11RLLRLRLLR : Box := [(73689976583629588,74279496396298625),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def boxR11RLLRLRLLRL : Box := [(73689976583629588,74279496396298625),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8476337448664696),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11RLLRLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLLRLRLLRL : EfficientHigh.check ruleR11RLLRLRLLRL boxR11RLLRLRLLRL = true := by decide +kernel

theorem areaR11RLLRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLLRL boxR11RLLRLRLLRL).symm.trans geometryR11RLLRLRLLRL) hit

def boxR11RLLRLRLLRR : Box := [(73689976583629588,74279496396298625),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8476337448664696,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11RLLRLRLLRR : FullHigh.Rule := .corner [⟨⟨16108589628780544,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨55949004409147392,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RLLRLRLLRR : EfficientHigh.check ruleR11RLLRLRLLRR boxR11RLLRLRLLRR = true := by decide +kernel

theorem areaR11RLLRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLLRR boxR11RLLRLRLLRR).symm.trans geometryR11RLLRLRLLRR) hit

theorem areaR11RLLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLRLLR 4 hit with left | right
  · exact areaR11RLLRLRLLRL p w left
  · exact areaR11RLLRLRLLRR p w right

theorem areaR11RLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLRLL 0 hit with left | right
  · exact areaR11RLLRLRLLL p w left
  · exact areaR11RLLRLRLLR p w right

def boxR11RLLRLRLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,348627279217151571),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]

def ruleR11RLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RLLRLRLR : EfficientHigh.check ruleR11RLLRLRLR boxR11RLLRLRLR = true := by decide +kernel

theorem areaR11RLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLR boxR11RLLRLRLR).symm.trans geometryR11RLLRLRLR) hit

theorem areaR11RLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLRL 8 hit with left | right
  · exact areaR11RLLRLRLL p w left
  · exact areaR11RLLRLRLR p w right

def boxR11RLLRLRR : Box := [(73100456770960552,74279496396298625),(348627279217151571,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3569602041299802),(-8610882487532389,-8341792409797002),(-764914723135673,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLLRLRR : FullHigh.Rule := .corner [⟨⟨16181045925166080,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨55876548112761856,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RLLRLRR : EfficientHigh.check ruleR11RLLRLRR boxR11RLLRLRR = true := by decide +kernel

theorem areaR11RLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRR boxR11RLLRLRR).symm.trans geometryR11RLLRLRR) hit

theorem areaR11RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLR 1 hit with left | right
  · exact areaR11RLLRLRL p w left
  · exact areaR11RLLRLRR p w right

theorem areaR11RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRL 5 hit with left | right
  · exact areaR11RLLRLL p w left
  · exact areaR11RLLRLR p w right

def boxR11RLLRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3569602041299802,3739583090885507),(-8610882487532389,-8341792409797002),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLLRR : FullHigh.Rule := .corner [⟨⟨56528383544389120,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨15529210493538816,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RLLRR : EfficientHigh.check ruleR11RLLRR boxR11RLLRR = true := by decide +kernel

theorem areaR11RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRR boxR11RLLRR).symm.trans geometryR11RLLRR) hit

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLR 3 hit with left | right
  · exact areaR11RLLRL p w left
  · exact areaR11RLLRR p w right

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 7 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,348848349146902460),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8341792409797002,-8072702332061615),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨56528383544389120,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨15529210493538816,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,74279496396298625),(348848349146902460,349290489006404238),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-8072702332061615),(-849905247928525,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨56528383544389120,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨15529210493538816,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (848,3578,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-339962099171410,-169981049585705),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨58014197462515712,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨14043396575412224,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LRLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR12LRLLL : Box := [(70742377520284405,71921417145622478),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12LRLLL : FullHigh.Rule := .corner [⟨⟨3622055703866880,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨63214000621456384,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5221537712604672,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLLL : EfficientHigh.check ruleR12LRLLL boxR12LRLLL = true := by decide +kernel

theorem areaR12LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLL boxR12LRLLL).symm.trans geometryR12LRLLL) hit

def boxR12LRLLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR12LRLLRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR12LRLLRLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR12LRLLRLLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1614540466412324)]

def ruleR12LRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LRLLRLLL : EfficientHigh.check ruleR12LRLLRLLL boxR12LRLLRLLL = true := by decide +kernel

theorem areaR12LRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRLLL boxR12LRLLRLLL).symm.trans geometryR12LRLLRLLL) hit

def boxR12LRLLRLLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR12LRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLLRLLR : EfficientHigh.check ruleR12LRLLRLLR boxR12LRLLRLLR = true := by decide +kernel

theorem areaR12LRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRLLR boxR12LRLLRLLR).symm.trans geometryR12LRLLRLLR) hit

theorem areaR12LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLRLL 8 hit with left | right
  · exact areaR12LRLLRLLL p w left
  · exact areaR12LRLLRLLR p w right

def boxR12LRLLRLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4249526239642621,4419507289228326),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12LRLLRLR : FullHigh.Rule := .corner [⟨⟨3503588071893248,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨63465494110184704,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5088511855849984,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLLRLR : EfficientHigh.check ruleR12LRLLRLR boxR12LRLLRLR = true := by decide +kernel

theorem areaR12LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRLR boxR12LRLLRLR).symm.trans geometryR12LRLLRLR) hit

theorem areaR12LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLRL 3 hit with left | right
  · exact areaR12LRLLRLL p w left
  · exact areaR12LRLLRLR p w right

def boxR12LRLLRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8341792409797002,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12LRLLRR : FullHigh.Rule := .corner [⟨⟨3532905875945984,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨63333906519722752,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5190781642259200,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLLRR : EfficientHigh.check ruleR12LRLLRR boxR12LRLLRR = true := by decide +kernel

theorem areaR12LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRR boxR12LRLLRR).symm.trans geometryR12LRLLRR) hit

theorem areaR12LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLR 4 hit with left | right
  · exact areaR12LRLLRL p w left
  · exact areaR12LRLLRR p w right

theorem areaR12LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLL 0 hit with left | right
  · exact areaR12LRLLL p w left
  · exact areaR12LRLLR p w right

def boxR12LRLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LRLRL : Box := [(70742377520284405,71921417145622478),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LRLRL : FullHigh.Rule := .corner [⟨⟨8843593416471808,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨63214000621456128,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12LRLRL : EfficientHigh.check ruleR12LRLRL boxR12LRLRL = true := by decide +kernel

theorem areaR12LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRL boxR12LRLRL).symm.trans geometryR12LRLRL) hit

def boxR12LRLRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LRLRRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LRLRRLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LRLRRLLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR12LRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRLRRLLL : EfficientHigh.check ruleR12LRLRRLLL boxR12LRLRRLLL = true := by decide +kernel

theorem areaR12LRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRLLL boxR12LRLRRLLL).symm.trans geometryR12LRLRRLLL) hit

def boxR12LRLRRLLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4249526239642621),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]

def ruleR12LRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLRRLLR : EfficientHigh.check ruleR12LRLRRLLR boxR12LRLRRLLR = true := by decide +kernel

theorem areaR12LRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRLLR boxR12LRLRRLLR).symm.trans geometryR12LRLRRLLR) hit

theorem areaR12LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRRLL 8 hit with left | right
  · exact areaR12LRLRRLLL p w left
  · exact areaR12LRLRRLLR p w right

def boxR12LRLRRLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4249526239642621,4419507289228326),(-8610882487532389,-8341792409797002),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LRLRRLR : FullHigh.Rule := .corner [⟨⟨8592099927743232,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨63465494110184704,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12LRLRRLR : EfficientHigh.check ruleR12LRLRRLR boxR12LRLRRLR = true := by decide +kernel

theorem areaR12LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRLR boxR12LRLRRLR).symm.trans geometryR12LRLRRLR) hit

theorem areaR12LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRRL 3 hit with left | right
  · exact areaR12LRLRRLL p w left
  · exact areaR12LRLRRLR p w right

def boxR12LRLRRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,348848349146902460),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8341792409797002,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LRLRRR : FullHigh.Rule := .corner [⟨⟨8723687518205440,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨63333906519722496,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12LRLRRR : EfficientHigh.check ruleR12LRLRRR boxR12LRLRRR = true := by decide +kernel

theorem areaR12LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRR boxR12LRLRRR).symm.trans geometryR12LRLRRR) hit

theorem areaR12LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRR 4 hit with left | right
  · exact areaR12LRLRRL p w left
  · exact areaR12LRLRRR p w right

theorem areaR12LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLR 0 hit with left | right
  · exact areaR12LRLRL p w left
  · exact areaR12LRLRR p w right

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRL 7 hit with left | right
  · exact areaR12LRLL p w left
  · exact areaR12LRLR p w right

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(348848349146902460,349290489006404238),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-8610882487532389,-8072702332061615),(-169981049585705,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨58014197462515712,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨14043396575412224,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,73100456770960552),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨58014197462515712,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨14043396575412224,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (848,3607,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨22937967801452288,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨20106548757189632,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨29013077479286016,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (848,3626,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(0,679924198342819),(-5818423737141462,-4366974826194882),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,-507691866857386)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (848,3863,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨47603176171294976,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8837861232669440,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨15616556633963520,[6, 2, 10, 11, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (848,3896,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0848B003
