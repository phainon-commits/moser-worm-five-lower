import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0651B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (651,307,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (651,307,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨9069786334193920,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11505602350272256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18398173416056064,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨18676591276087552,[2, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14407440661318144,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR00RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR00RLL : native3View.lookup (651,307,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR00RLR : native3View.lookup (651,307,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨9069786334193920,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11505602350272256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18398173416056064,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨18676591276087552,[2, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14407440661318144,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (651,307,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (651,307,4,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,4,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (651,307,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨9069786334193920,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11505602350272256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18398173416056064,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨18676591276087552,[2, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14407440661318144,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01RLL : native3View.lookup (651,307,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01RLR : native3View.lookup (651,307,7,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,307,7,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-12238635570170754),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨9069786334193920,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11505602350272256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18398173416056064,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨18676591276087552,[2, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14407440661318144,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (651,307,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (651,308,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (651,308,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (651,308,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (651,308,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (651,308,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (651,308,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (651,308,5,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,5,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (651,308,6,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,6,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RLL : native3View.lookup (651,308,7,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,7,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RLR : native3View.lookup (651,308,8,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,8,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RRL : native3View.lookup (651,308,9,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,9,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03RRR : native3View.lookup (651,308,10,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,308,10,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (651,308,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 5, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 10, 11]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04RLR : native3View.lookup (651,309,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04RRR : native3View.lookup (651,309,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,1,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (651,309,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (651,309,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (651,309,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 4, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (651,309,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RLL : native3View.lookup (651,309,5,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,5,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RLR : native3View.lookup (651,309,6,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,6,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RRL : native3View.lookup (651,309,7,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,7,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RRR : native3View.lookup (651,309,8,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,309,8,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (651,309,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (651,310,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (651,310,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (651,310,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 5, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (651,310,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07RLL : native3View.lookup (651,310,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07RLR : native3View.lookup (651,310,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07RRL : native3View.lookup (651,310,5,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,5,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07RRR : native3View.lookup (651,310,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (651,310,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (651,310,7,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,7,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (651,310,8,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,8,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RLL : native3View.lookup (651,310,9,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,9,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RLR : native3View.lookup (651,310,10,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,10,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RRL : native3View.lookup (651,310,11,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,11,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RRR : native3View.lookup (651,310,12,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,310,12,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (651,310,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (651,316,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,316,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LRR : native3View.lookup (651,316,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,316,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR09RLL : native3View.lookup (651,316,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,316,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR09RLR : native3View.lookup (651,316,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,316,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR09RRL : native3View.lookup (651,316,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,316,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR09RRR : native3View.lookup (651,316,5,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,316,5,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (651,316,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (651,317,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,317,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (651,317,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,317,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR10RLL : native3View.lookup (651,317,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,317,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR10RLR : native3View.lookup (651,317,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,317,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR10RRL : native3View.lookup (651,317,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,317,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR10RRR : native3View.lookup (651,317,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,317,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (651,317,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (651,319,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,319,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (651,319,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,319,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR11RLL : native3View.lookup (651,319,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,319,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR11RLR : native3View.lookup (651,319,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,319,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR11RRL : native3View.lookup (651,319,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,319,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR11RRR : native3View.lookup (651,319,5,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,319,5,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (651,319,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 3, 5, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done))) .done) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (651,322,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (651,322,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LLR : native3View.lookup (651,322,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (651,322,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (651,322,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR13RLL : native3View.lookup (651,322,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR13RLR : native3View.lookup (651,322,5,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,5,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR13RRL : native3View.lookup (651,322,6,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,6,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR13RRR : native3View.lookup (651,322,7,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,322,7,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (651,322,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (651,324,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (651,324,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,324,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done))))

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (651,324,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,324,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR15RLL : native3View.lookup (651,324,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,324,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR15RLR : native3View.lookup (651,324,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,324,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR15RRL : native3View.lookup (651,324,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,324,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR15RRR : native3View.lookup (651,324,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(651,324,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (651,324,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0651B001
