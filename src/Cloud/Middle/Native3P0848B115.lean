import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B115
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(67205258644270184,68384298269608258),(343100530973379353,343984810692382908),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(67205258644270184,68384298269608258),(343100530973379353,343984810692382908),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(67205258644270184,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨24715199205737472,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13256497385907712,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨11675149742125824,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨15590363092408832,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6820384611748096,[1, 4, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,3294,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨29377816593908736,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20902456529943040,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4516385412963328,[6, 2, 7, 10, 1, 3, 8, 4, 5, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6302069803406848,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9934650154717952,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1024215542988032,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) (.branch (1,3) (.branch (2,2) (.branch (1,1) .done .done) .done) .done) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨29377816593908736,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20902456529943040,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4516385412963328,[6, 2, 7, 10, 1, 3, 8, 4, 5, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6302069803406848,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9934650154717952,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1024215542988032,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) (.branch (1,3) (.branch (2,2) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done) .done) .done) .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,3303,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨29377816593908736,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20902456529943040,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4516385412963328,[6, 2, 7, 10, 1, 3, 8, 4, 5, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6302069803406848,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9934650154717952,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1024215542988032,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨29377816593908736,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20902456529943040,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4516385412963328,[6, 2, 7, 10, 1, 3, 8, 4, 5, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6302069803406848,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9934650154717952,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1024215542988032,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,3303,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨37266806972621056,[2, 7, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 4 9 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18845367820659456,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13352355221677568,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2593064022969856,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,3305,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨37266806972621056,[2, 7, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 4 9 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18845367820659456,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13352355221677568,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2593064022969856,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,3305,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨37266806972621056,[2, 7, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 4 9 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18845367820659456,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13352355221677568,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2593064022969856,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,3305,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨37266806972621056,[2, 7, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 4 9 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18845367820659456,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13352355221677568,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2593064022969856,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,3305,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨12219452978596352,[8, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24064806700431872,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24210659374409984,[6, 2, 7, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5079698959604480,[2, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6482976024885248,[6, 2, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨12219452978596352,[8, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24064806700431872,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24210659374409984,[6, 2, 7, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5079698959604480,[2, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6482976024885248,[6, 2, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨12219452978596352,[8, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24064806700431872,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24210659374409984,[6, 2, 7, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5079698959604480,[2, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6482976024885248,[6, 2, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,3307,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨33513790920784896,[7, 1, 11, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4135952913129472,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22210199420085248,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5929723547439104,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6267927236489216,[6, 2, 10, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,3309,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨33513790920784896,[7, 1, 11, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4135952913129472,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22210199420085248,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5929723547439104,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6267927236489216,[6, 2, 10, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,3309,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨33513790920784896,[7, 1, 11, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4135952913129472,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22210199420085248,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5929723547439104,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6267927236489216,[6, 2, 10, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,3309,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (848,3316,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3316,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (848,3316,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3316,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (848,3316,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3316,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,3316,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (848,3316,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3316,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (848,3316,4,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3316,4,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (848,3316,5,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3316,5,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,3316,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (848,3318,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (848,3318,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,3318,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (848,3318,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (848,3318,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (848,3318,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (848,3318,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,3318,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR15LLL : native3View.lookup (848,3318,6,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,6,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (848,3318,7,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,7,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (848,3318,8,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3318,8,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,3318,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B115
