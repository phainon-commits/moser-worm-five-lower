import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0258B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨22392463239761408,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨20821509642590464,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨13604367561085952,[2, 8, 1, 4, 0]⟩,.terminal⟩,⟨⟨15239253594490112,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (258,416,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,416,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (258,416,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,416,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (258,416,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR01RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (258,418,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,418,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (258,418,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (258,418,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,418,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (258,418,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,418,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (258,418,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (258,419,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,419,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (0,1) .done .done) .done)) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (258,419,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (258,419,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,419,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (258,419,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (258,419,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (258,419,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,419,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (258,419,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,419,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (258,419,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (258,421,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,421,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR07RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR07RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07RRL : native3View.lookup (258,421,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,421,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (258,421,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (258,421,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,421,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (258,421,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (258,421,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR10LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR10LLR : native3View.lookup (258,423,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,423,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨35220873739650304,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨24724827167351552,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨12111893130926080,[8, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (258,423,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4, 7]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨35220873739650304,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨24724827167351552,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨12111893130926080,[8, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (258,423,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (258,423,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (258,640,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (258,640,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15LLL : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (258,712,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(258,712,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (258,712,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0258B002
