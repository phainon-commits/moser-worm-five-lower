import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B117
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨39839751402704128,[7, 1, 3, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 7 true (.side 3 true) (.cut 3 6 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨19349338710799872,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7521542713822464,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5346961210601472,[7, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,12172,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨28402229970006272,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6514041735960064,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37141322331961600,[6, 2, 7, 1, 3, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨28402229970006272,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6514041735960064,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37141322331961600,[6, 2, 7, 1, 3, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (784,12177,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12177,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (784,12177,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12177,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,12177,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨28402229970006272,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6514041735960064,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37141322331961600,[6, 2, 7, 1, 3, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (784,12177,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12177,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,12177,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨28402229970006272,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6514041735960064,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37141322331961600,[6, 2, 7, 1, 3, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (784,12177,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12177,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (784,12177,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12177,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,12177,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨28402229970006272,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6514041735960064,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37141322331961600,[6, 2, 7, 1, 3, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (784,12177,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12177,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,12177,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨33390355095990528,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29581325660803584,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5332193006758912,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3753720274374912,[7, 1, 11, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨33390355095990528,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29581325660803584,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5332193006758912,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3753720274374912,[7, 1, 11, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,12180,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨33366932907943424,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18327086733506304,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16410670282006272,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3952904114471936,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)) .done)) .done) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨33366932907943424,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18327086733506304,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16410670282006272,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3952904114471936,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,12181,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨33366932907943424,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18327086733506304,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16410670282006272,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3952904114471936,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,12181,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LLL : native3View.lookup (784,12183,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12183,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (784,12183,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12183,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (784,12183,5,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12183,5,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (784,12183,6,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12183,6,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,12183,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,12184,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LLL : native3View.lookup (784,12184,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LRR : native3View.lookup (784,12184,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (784,12184,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (784,12184,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (784,12184,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (784,12184,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,12184,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RLL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RLL : native3View.lookup (784,12184,6,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,6,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (784,12184,7,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,7,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (784,12184,8,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,8,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (784,12184,9,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,9,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,12184,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LLL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (784,12184,10,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,10,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (784,12184,11,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,11,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (784,12184,12,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,12,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (784,12184,13,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,13,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,12184,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (784,12184,14,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,14,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (784,12184,15,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,15,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (784,12184,16,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,16,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (784,12184,17,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12184,17,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(10611356628042660,14148475504056880),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,12184,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,12185,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,3) (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)) .done) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,12185,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B117
