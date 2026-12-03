import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B605
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,31887,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (768,31887,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31887,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,31887,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,31887,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (768,31887,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31887,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨51117744885060096,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3028674805074432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5823212078330368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6937575443763968,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5150386825699072,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,31887,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04RLL : native3View.lookup (768,31911,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,31911,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (768,31911,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05LRL : native3View.lookup (768,31911,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (768,31911,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (768,31911,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,31911,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (768,31911,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (768,31911,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31911,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,31911,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (768,31912,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31912,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (768,31912,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31912,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (768,31912,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31912,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (768,31912,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31912,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,31912,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨60702596461458688,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11354997576469248,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (768,31914,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31914,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨60702596461458688,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11354997576469248,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,31914,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨60702596461458688,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11354997576469248,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (768,31914,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31914,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨60702596461458688,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11354997576469248,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,31914,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨46526181795656448,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16238766040372224,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9292646201899264,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (768,31916,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31916,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨46526181795656448,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16238766040372224,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9292646201899264,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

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

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨46526181795656448,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16238766040372224,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9292646201899264,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (768,31916,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31916,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨46526181795656448,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16238766040372224,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9292646201899264,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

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

theorem source_R10 : hybridView.lookup (768,31916,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨46526181795656448,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16238766040372224,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9292646201899264,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (768,31916,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31916,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (768,31916,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31916,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨46526181795656448,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16238766040372224,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9292646201899264,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (768,31916,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31916,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (768,31916,5,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31916,5,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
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

theorem source_R11 : hybridView.lookup (768,31916,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (768,31920,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (768,31920,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,31920,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (768,31920,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (768,31920,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,31920,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14LLR : native3View.lookup (768,31920,4,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,4,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (768,31920,5,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,5,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,31920,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (768,31920,6,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,6,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (768,31920,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,31920,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨47967559707956736,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12688759354952192,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11126471286066176,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨274803688952832,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,31920,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B605
