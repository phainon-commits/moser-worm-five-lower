import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B140
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR00LLL : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR00RLL : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (848,3912,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3912,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,3912,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,3913,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR02RLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (848,3913,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3913,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,3913,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨28760089552303872,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨40693494022556416,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2604010463067648,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,3914,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (848,3917,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3917,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (848,3917,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (848,3917,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3917,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,3917,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨24101764935256064,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21942406062036224,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20036314322403584,[6, 2, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5977108718232064,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,3918,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(67205258644270184,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨24101764935256064,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21942406062036224,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20036314322403584,[6, 2, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5977108718232064,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,3918,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done))

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (848,3919,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LLL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (848,3919,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3919,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09LLR : native3View.lookup (848,3919,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3919,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (848,3919,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3919,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (848,3919,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3919,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (848,3919,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3919,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (848,3919,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done)))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,3919,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR11LLL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (848,3919,5,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3919,5,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,3919,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨34418979622129664,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3429364968244736,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7602940800525824,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨4140707304750336,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6561238611224064,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨15904362731053312,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,3921,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (848,3921,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3921,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨34418979622129664,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3429364968244736,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7602940800525824,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨4140707304750336,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6561238611224064,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨15904362731053312,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨34418979622129664,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3429364968244736,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7602940800525824,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨4140707304750336,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6561238611224064,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨15904362731053312,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,3921,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨34418979622129664,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3429364968244736,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7602940800525824,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨4140707304750336,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6561238611224064,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨15904362731053312,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,3921,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨34418979622129664,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3429364968244736,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7602940800525824,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨4140707304750336,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6561238611224064,[6, 2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨15904362731053312,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,3921,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B140
