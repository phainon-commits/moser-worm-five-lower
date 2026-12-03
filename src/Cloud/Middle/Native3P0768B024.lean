import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(353711887601422013,367860363105478894),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

def boxR00R : Box := [(66026219018932111,68384298269608258),(360786125353450453,367860363105478894),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,5404,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (768,5451,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5451,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,5451,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR02LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR02LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (768,5461,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5461,0,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR02RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (768,5461,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5461,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,5461,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR03LL : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR03LRL : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(66026219018932111,68384298269608258),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,68384298269608258),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,5461,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,5466,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,5466,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR06LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (768,5487,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5487,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR06RLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR06RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,5487,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,5491,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,5491,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(367860363105478894,374934600857507334),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR09RLL : native3View.lookup (768,5514,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5514,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR09RLR : native3View.lookup (768,5514,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5514,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,5514,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 8, 12, 0, 9]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(382008838609535774,389083076361564214),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

theorem exactR10RLL : native3View.lookup (768,5514,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5514,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(389083076361564214,396157314113592655),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 2, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(0,7074237752028440),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,5514,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (768,5552,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5552,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 12, 0, 4]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,5552,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12, 0, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (768,5552,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5552,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12, 0, 4]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 0, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (768,5552,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR13LLL : native3View.lookup (768,5836,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5836,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (768,5836,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5836,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,5836,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR14LLL : native3View.lookup (768,5836,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5836,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (768,5836,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5836,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (768,5836,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5836,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,1) .done .done))

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,5836,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

theorem exactR15LLL : native3View.lookup (768,5836,5,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,5836,5,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,5836,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B024
