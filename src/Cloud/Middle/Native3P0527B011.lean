import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (527,620,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (527,620,7,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,7,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR00RRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,620,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (527,620,8,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,8,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (527,620,9,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,9,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01RRL : native3View.lookup (527,620,10,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,10,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,620,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,620,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (527,620,11,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,11,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (527,620,12,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,12,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,0) (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done) .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,620,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (527,620,13,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,13,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (527,620,14,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,14,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) .done (.branch (1,1) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,620,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR05RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (527,620,15,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,15,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (527,620,16,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,16,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RRL : native3View.lookup (527,620,17,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,620,17,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,620,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,624,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR07RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR07RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07RLL : native3View.lookup (527,624,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,624,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,624,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,624,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,21222713256085320),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (527,624,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,624,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(21222713256085320,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 5]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,624,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR10L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR10LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR10LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,628,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (527,628,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,628,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (527,628,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,628,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,628,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,628,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR13L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,628,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR14L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR14LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR14LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,628,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (527,628,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,628,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (527,628,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,628,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,628,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B011
