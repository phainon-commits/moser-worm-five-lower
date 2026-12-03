import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B067
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (527,4389,11,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,11,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,4389,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (527,4389,12,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,12,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (527,4389,13,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,13,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (527,4389,14,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,14,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (527,4389,15,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,15,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,4389,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 6]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02LLR : native3View.lookup (527,4389,16,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,16,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (527,4389,17,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,17,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (527,4389,18,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,18,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (527,4389,19,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,19,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,4389,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (527,4397,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4397,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,4397,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,4397,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,4397,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,4397,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 12]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (527,4397,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4397,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR07RLL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (527,4397,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4397,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 5, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,4397,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (527,4397,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4397,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (527,4397,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4397,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,4397,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (2,1) .done .done) .done) .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 8, 5, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,4398,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (527,4398,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4398,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,4398,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (527,4398,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4398,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 8, 5, 4, 12]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (527,4398,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4398,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 8, 5, 4, 12]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,4398,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (527,4398,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4398,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 8, 5, 4, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (527,4398,4,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4398,4,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (527,4398,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4398,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,4398,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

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

def boxR13R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13RLL : native3View.lookup (527,4407,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (527,4407,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (527,4407,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13RRR : native3View.lookup (527,4407,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,3,0),boxR13RRR,exactR13RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,4407,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14RLL : native3View.lookup (527,4407,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14RLR : native3View.lookup (527,4407,5,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,5,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14RRL : native3View.lookup (527,4407,6,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,6,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14RRR : native3View.lookup (527,4407,7,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,7,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,4407,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (527,4407,8,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,8,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (527,4407,9,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4407,9,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,4407,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B067
