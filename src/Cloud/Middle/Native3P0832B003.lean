import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (832,392,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,392,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (832,392,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,392,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,392,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (832,449,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (832,462,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,462,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (832,462,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,1768559438007110),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (832,557,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR04LL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR04LRL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (832,614,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,614,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,614,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR05L : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR05LL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR05LLL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (832,614,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,614,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR05RL : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,614,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63668139768255964),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR06L : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR06LL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR06LRL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (832,619,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,619,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,619,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR07LL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR07LLL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,619,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR08LL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR08LRL : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def boxR08RL : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (832,620,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨36567504884506880,[9, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨13292478721332224,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨11330140272269568,[2, 1, 8, 4, 5, 0, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨10867470159819264,[9, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) (.branch (0,0) .done .done) .done))))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (832,699,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,699,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨36567504884506880,[9, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨13292478721332224,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨11330140272269568,[2, 1, 8, 4, 5, 0, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨10867470159819264,[9, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,699,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR10LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (832,708,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,708,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (832,708,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,708,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨26303548753508864,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨44268516972433152,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1485528311985920,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR10RLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (832,708,2,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,708,2,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨26303548753508864,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨44268516972433152,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1485528311985920,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,708,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (832,729,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,729,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (832,729,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,729,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,729,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨1259190460491008,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨54133616822538752,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2715401738709504,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13949385016188672,[10, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (832,742,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,742,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨1259190460491008,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨54133616822538752,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2715401738709504,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13949385016188672,[10, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨1259190460491008,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨54133616822538752,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2715401738709504,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13949385016188672,[10, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,742,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (832,758,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,758,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,758,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(339563412097365133,367860363105478894),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,794,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRL : native3View.lookup (832,828,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,828,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (832,828,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,828,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (832,828,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,828,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (832,828,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,828,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,828,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B003
