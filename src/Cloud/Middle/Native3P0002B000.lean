import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0002B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 11, 12, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (2,198,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (2,198,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (2,198,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,198,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (2,198,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,198,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (2,198,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (2,198,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,198,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (2,198,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 6, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (2,210,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLL : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (2,210,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,210,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (2,210,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,210,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (2,210,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RLL : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (2,210,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,210,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (2,210,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(0,7074237752028440),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 1]⟩,.terminal⟩] .done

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

def boxR07R : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (2,278,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (2,278,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,278,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08LRR : native3View.lookup (2,278,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,278,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (2,278,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,278,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08RRR : native3View.lookup (2,278,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,278,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (2,278,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 1, 8]⟩,(.cut 1 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (2,278,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LLL : Box := [(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (2,278,4,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,278,4,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (2,278,5,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,278,5,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 7, 8]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (2,278,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (2,311,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (2,311,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,311,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (2,311,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,311,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 11, 12]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (2,311,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-24477271140341506),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (2,311,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 11, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11, 12]⟩,(.cut 1 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (2,312,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,312,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 11, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (2,312,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(0,7074237752028440),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(7074237752028440,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (2,312,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(2,312,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (2,312,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0002B000
