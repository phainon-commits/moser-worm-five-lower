import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B139
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (848,3899,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3899,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (848,3899,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3899,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨54282167641932032,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨16982529770329088,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨792896625666816,[0, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (848,3899,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3899,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (848,3899,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3899,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨54282167641932032,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨16982529770329088,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨792896625666816,[0, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,3899,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,3899,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (0,0) (.branch (2,0) (.branch (1,0) .done (.branch (0,1) .done .done)) .done) .done)) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,3899,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨37790949535154176,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14708093851835136,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10119681173691136,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨9438869477247488,[6, 2, 7, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,3901,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (848,3901,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3901,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (848,3901,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3901,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨37790949535154176,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14708093851835136,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10119681173691136,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨9438869477247488,[6, 2, 7, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (848,3901,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3901,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (848,3901,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3901,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨37790949535154176,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14708093851835136,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10119681173691136,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨9438869477247488,[6, 2, 7, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,3901,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨37790949535154176,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14708093851835136,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10119681173691136,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨9438869477247488,[6, 2, 7, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨37790949535154176,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14708093851835136,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10119681173691136,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨9438869477247488,[6, 2, 7, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,3901,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨42916166493046016,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13917774551418112,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11117114695116800,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨4106538298347008,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,3902,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR07LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07LLR : native3View.lookup (848,3902,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3902,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨42916166493046016,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13917774551418112,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11117114695116800,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨4106538298347008,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨42916166493046016,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13917774551418112,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11117114695116800,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨4106538298347008,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,3902,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨64082940740169728,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4724630157834240,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨3250023139923968,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (848,3903,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3903,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,3903,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (848,3903,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3903,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,3903,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR10LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (848,3903,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3903,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(67205258644270184,68384298269608258),(339563412097365133,340447691816368688),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,3903,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,3905,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RLL : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (848,3905,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3905,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(67205258644270184,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,3905,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (848,3911,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RLL : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (848,3911,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3911,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (848,3911,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,3912,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B139
