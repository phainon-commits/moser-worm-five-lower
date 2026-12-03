import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0261B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]

def boxR00L : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]

def boxR00LL : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR00LLL : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR00LLL : native3View.lookup (261,29,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(261,29,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨28445599950975232,[0, 8, 1, 6]⟩,.terminal⟩,⟨⟨43611994086952704,[8, 1, 5, 6, 0]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00LRL : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR00LRL : native3View.lookup (261,29,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(261,29,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨28445599950975232,[0, 8, 1, 6]⟩,.terminal⟩,⟨⟨43611994086952704,[8, 1, 5, 6, 0]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 4, 6, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (261,29,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01L : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01LL : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR01LLL : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 5, 4, 6, 0]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨28445599950975232,[0, 8, 1, 6]⟩,.terminal⟩,⟨⟨43611994086952704,[8, 1, 5, 6, 0]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01LRL : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR01LRL : native3View.lookup (261,29,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(261,29,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨28445599950975232,[0, 8, 1, 6]⟩,.terminal⟩,⟨⟨43611994086952704,[8, 1, 5, 6, 0]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,18864634005409174),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(-5439393586742557,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (261,29,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0261B000
