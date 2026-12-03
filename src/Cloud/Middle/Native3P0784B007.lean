import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (784,1126,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1126,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done) .done))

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

theorem source_R00 : hybridView.lookup (784,1126,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨33785031641276160,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1707189588072960,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨28502237149598976,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨6789769379834112,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1273366279145728,[2, 10, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (784,1127,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1127,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨33785031641276160,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1707189588072960,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨28502237149598976,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨6789769379834112,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1273366279145728,[2, 10, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01RRR : native3View.lookup (784,1127,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1127,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (784,1127,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨57487659474941952,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨5299615372542720,[10, 1, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨448006128776192,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7573261553331712,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1249051508335360,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (784,1129,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1129,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR02RRR : native3View.lookup (784,1129,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1129,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,1129,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨57487659474941952,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨5299615372542720,[10, 1, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨448006128776192,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7573261553331712,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1249051508335360,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,1129,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨57487659474941952,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨5299615372542720,[10, 1, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨448006128776192,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7573261553331712,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1249051508335360,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,1129,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (784,1209,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1209,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨1765657528076544,[5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16614038714463744,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26214796489625344,[8, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27463101305762304,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨1765657528076544,[5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16614038714463744,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26214796489625344,[8, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27463101305762304,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨1765657528076544,[5, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16614038714463744,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26214796489625344,[8, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27463101305762304,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,1209,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (784,1241,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1241,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (784,1241,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1241,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,1241,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,1241,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (784,1244,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1244,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (784,1244,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1244,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,1244,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,1244,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (784,1267,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1267,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨43614261626883840,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨28443332411044096,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,1267,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (784,1267,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1267,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨43614261626883840,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨28443332411044096,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,1267,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (784,1275,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1275,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,1275,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def boxR13L : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def boxR13LL : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def boxR13LLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,1281,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def boxR14L : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def boxR14LL : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def boxR14LLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-1614540466412324,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,1282,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (784,1292,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,1292,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,1292,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B007
