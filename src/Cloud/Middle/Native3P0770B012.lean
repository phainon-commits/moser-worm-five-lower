import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0770B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (770,2956,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (770,2987,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (770,2987,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (770,2987,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (770,2987,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (770,2987,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (770,2987,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (770,2987,6,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,2987,6,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (770,2987,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (770,2987,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (770,3029,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3029,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (770,3029,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3029,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (770,3029,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (770,3029,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3029,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (770,3029,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3029,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (770,3029,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (770,3033,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨23268311245597440,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨32052879452288768,[2, 1, 11, 3, 12, 9]⟩,.terminal⟩,⟨⟨16736403340041728,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (770,3041,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨23268311245597440,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨32052879452288768,[2, 1, 11, 3, 12, 9]⟩,.terminal⟩,⟨⟨16736403340041728,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (770,3041,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (770,3041,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3041,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (770,3041,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3041,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨23268311245597440,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨32052879452288768,[2, 1, 11, 3, 12, 9]⟩,.terminal⟩,⟨⟨16736403340041728,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (770,3041,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (770,3041,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3041,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (770,3041,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3041,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨23268311245597440,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨32052879452288768,[2, 1, 11, 3, 12, 9]⟩,.terminal⟩,⟨⟨16736403340041728,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (770,3041,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨33677090754740736,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨7227476559884544,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩,⟨⟨31153026723302656,[9, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (770,3044,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11RL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11RRL : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (770,3047,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3047,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (770,3047,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (770,3054,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (770,3054,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3054,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (770,3054,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(770,3054,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR13R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (770,3054,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (770,3054,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (770,3054,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0770B012
