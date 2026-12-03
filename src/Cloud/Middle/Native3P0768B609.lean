import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B609
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 7, 1]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,32377,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 10, 1, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 7, 1, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 7, 1, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (768,32385,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (768,32385,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,32385,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RLL : native3View.lookup (768,32385,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RLR : native3View.lookup (768,32385,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (768,32385,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (768,32385,5,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,5,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,32385,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03LL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,32385,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RLL : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR04RLL : native3View.lookup (768,32385,6,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,6,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR04RLR : native3View.lookup (768,32385,7,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32385,7,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,32385,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨51793352570881280,[0, 6, 7, 1, 8]⟩,.terminal⟩,⟨⟨20264241467046656,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (768,32413,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨51793352570881280,[0, 6, 7, 1, 8]⟩,.terminal⟩,⟨⟨20264241467046656,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 1, 11, 8]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,32413,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨51793352570881280,[0, 6, 7, 1, 8]⟩,.terminal⟩,⟨⟨20264241467046656,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨51793352570881280,[0, 6, 7, 1, 8]⟩,.terminal⟩,⟨⟨20264241467046656,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (768,32413,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 10, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 8]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,32416,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,3) .done .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,32416,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 7, 1, 11]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,32416,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11RLL : native3View.lookup (768,32416,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32416,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(382008838609535774,389083076361564214),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11RRL : native3View.lookup (768,32416,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32416,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(389083076361564214,396157314113592655),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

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

theorem source_R11 : hybridView.lookup (768,32416,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨15068903826558976,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨34611562519138816,[0, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨22377127692230144,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,32458,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,32458,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨12169764852624640,[9, 2, 7, 10, 1, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16053473279731968,[10, 1, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25831898940711168,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18002456964860160,[10, 1, 8, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done)))))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨12169764852624640,[9, 2, 7, 10, 1, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16053473279731968,[10, 1, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25831898940711168,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18002456964860160,[10, 1, 8, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,32566,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR15RLR : native3View.lookup (768,32655,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32655,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR15RRL : native3View.lookup (768,32655,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32655,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR15RRR : native3View.lookup (768,32655,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32655,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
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

theorem source_R15 : hybridView.lookup (768,32655,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B609
