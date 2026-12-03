import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B098
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (784,11726,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11726,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨15374637333443840,[6, 2, 7, 10, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35811647665217024,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨20871309039267072,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,11726,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LL : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR01LLL : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (784,11726,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11726,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨15374637333443840,[6, 2, 7, 10, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35811647665217024,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨20871309039267072,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR01RLL : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (784,11726,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11726,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨15374637333443840,[6, 2, 7, 10, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35811647665217024,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨20871309039267072,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))) .done))) .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨15374637333443840,[6, 2, 7, 10, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35811647665217024,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨20871309039267072,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,11726,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(-3399620991714099,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨23111957923601152,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨34832854430851840,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14112781683474944,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,11732,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨28969575788723456,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15931116924862208,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13564323028474368,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13592578295867904,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done))))) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,11737,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨28969575788723456,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15931116924862208,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13564323028474368,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13592578295867904,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,11737,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (784,11740,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (784,11740,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,11740,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (784,11740,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (784,11740,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,11740,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RLL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (784,11740,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (784,11740,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (784,11740,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11740,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,11740,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (784,11741,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11741,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,0) .done .done)))) .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,11741,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,11741,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (784,11741,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11741,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨16958619197902848,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11878028920526336,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11126991059590144,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12483923122384896,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19610031737523712,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,11741,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨6317288480589568,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15474804565635328,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38926368250231296,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5610475694325248,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5728657047146496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,11742,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨6317288480589568,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15474804565635328,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38926368250231296,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5610475694325248,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5728657047146496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,11742,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (784,11743,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11743,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨19057978813087232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22989610892959744,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7002292894176256,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12576116267018752,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10431595170685952,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (784,11743,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11743,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨19057978813087232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22989610892959744,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7002292894176256,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12576116267018752,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10431595170685952,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,11743,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨19057978813087232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22989610892959744,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7002292894176256,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12576116267018752,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10431595170685952,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)))) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (784,11743,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11743,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨19057978813087232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22989610892959744,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7002292894176256,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12576116267018752,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10431595170685952,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (784,11743,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11743,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨19057978813087232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22989610892959744,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7002292894176256,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12576116267018752,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10431595170685952,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,11743,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-679924198342820,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨19057978813087232,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22989610892959744,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7002292894176256,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12576116267018752,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10431595170685952,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) .done .done))) (.branch (0,0) .done .done)))) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,11743,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B098
