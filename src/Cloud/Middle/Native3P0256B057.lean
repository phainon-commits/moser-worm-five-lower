import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (256,13085,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 1, 11]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR01LLR : native3View.lookup (256,13085,9,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13085,9,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01LRL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (256,13085,10,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13085,10,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR01LRR : native3View.lookup (256,13085,11,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13085,11,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (256,13085,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02LLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR02LLR : native3View.lookup (256,13085,12,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13085,12,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02LRL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR02LRR : native3View.lookup (256,13085,13,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13085,13,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (256,13085,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done)))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (256,13091,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (256,13091,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,68384298269608258),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (256,13091,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done)))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RLL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (256,13097,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (256,13097,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (256,13097,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (256,13097,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (256,13097,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (256,13097,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (256,13097,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RLL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (256,13097,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (256,13097,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (256,13097,6,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13097,6,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (256,13097,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 12, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (256,13100,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13100,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (256,13100,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (256,13100,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13100,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (256,13100,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13100,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (256,13100,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13100,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (256,13100,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13100,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (256,13100,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 12, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (256,13103,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13103,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨1184519329366784,[6, 0, 9, 8, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32537165603187968,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13044490128414976,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨25291418976958208,[0, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (256,13103,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨1184519329366784,[6, 0, 9, 8, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32537165603187968,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13044490128414976,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨25291418976958208,[0, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (256,13103,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13103,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨1184519329366784,[6, 0, 9, 8, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32537165603187968,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13044490128414976,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨25291418976958208,[0, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (256,13103,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨1184519329366784,[6, 0, 9, 8, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32537165603187968,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13044490128414976,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨25291418976958208,[0, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (256,13103,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨1184519329366784,[6, 0, 9, 8, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32537165603187968,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13044490128414976,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨25291418976958208,[0, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (256,13103,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13103,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (256,13103,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0256B057
