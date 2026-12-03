import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0774B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR00LLL : native3View.lookup (774,53,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(774,53,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (774,53,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(774,53,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4, 5, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (774,53,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (774,53,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LLL : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (774,60,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(774,60,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02RL : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (774,60,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LLL : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (774,60,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(774,60,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 5]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (774,60,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (774,94,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8, 4, 12, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (774,94,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 5]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (774,95,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR07LL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 5]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (774,95,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LLL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 2, 3, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RLL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (774,95,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (774,95,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 9, 2, 3, 1, 11, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(14148475504056880,28296951008113761),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (774,95,4,0) = some boxR10 := by native_decide
end FifthStrict.CloudMiddle.Native3P0774B000
