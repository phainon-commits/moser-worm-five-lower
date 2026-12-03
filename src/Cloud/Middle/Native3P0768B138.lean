import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B138
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00LRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (768,26158,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26158,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) .done .done))) .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (768,26158,5,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26158,5,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,26158,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01LRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (0,3) .done .done))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR01LRR : native3View.lookup (768,26158,6,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26158,6,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (0,3) .done .done))

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) .done (.branch (2,3) (.branch (0,0) (.branch (2,1) .done .done) .done) .done))

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,26158,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (0,3) .done .done))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR02RRR : native3View.lookup (768,26158,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26158,7,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,26158,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨68588301941533440,[6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3469292096394496,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (768,26158,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26158,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,26158,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(353711887601422013,360786125353450453),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨23400046360361216,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13103154827853056,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35554392849713664,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR04RRL : native3View.lookup (768,26161,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR04RRR : native3View.lookup (768,26161,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,26161,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(353711887601422013,360786125353450453),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨23400046360361216,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13103154827853056,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35554392849713664,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RLL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR05RLL : native3View.lookup (768,26161,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR05RLR : native3View.lookup (768,26161,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR05RRL : native3View.lookup (768,26161,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR05RRR : native3View.lookup (768,26161,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,26161,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨23400046360361216,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13103154827853056,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35554392849713664,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR06RLL : native3View.lookup (768,26161,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR06RLR : native3View.lookup (768,26161,7,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,7,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR06RRR : native3View.lookup (768,26161,8,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26161,8,0),boxR06RRR,exactR06RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,26161,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR07LLL : native3View.lookup (768,26167,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR07LLR : native3View.lookup (768,26167,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR07LRL : native3View.lookup (768,26167,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR07LRR : native3View.lookup (768,26167,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR07RLL : native3View.lookup (768,26167,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR07RLR : native3View.lookup (768,26167,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR07RRL : native3View.lookup (768,26167,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR07RRR : native3View.lookup (768,26167,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,26167,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08LLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,26167,8,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,8,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (768,26167,9,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,9,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (768,26167,10,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,10,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (768,26167,11,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,11,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (768,26167,12,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,12,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (768,26167,13,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,13,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (768,26167,14,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,14,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,26167,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09LLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (768,26167,15,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,15,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (768,26167,16,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,16,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09LRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (768,26167,17,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,17,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)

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

def boxR09R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (768,26167,18,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,18,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,26167,19,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,19,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,26167,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR10RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR10RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR10RLR : native3View.lookup (768,26167,20,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,20,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR10RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR10RRR : native3View.lookup (768,26167,21,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26167,21,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,26167,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR11LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR11LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR11LRR : native3View.lookup (768,26173,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,0,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR11RL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR11RRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR11RRR : native3View.lookup (768,26173,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,1,0),boxR11RRR,exactR11RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,26173,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR12LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR12LRR : native3View.lookup (768,26173,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR12RRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR12RRR : native3View.lookup (768,26173,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,3,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (768,26173,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (768,26173,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (768,26173,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (768,26173,6,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,6,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,26173,7,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,7,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13RRR : native3View.lookup (768,26173,8,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,8,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (768,26173,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (768,26173,9,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,9,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (768,26173,10,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,10,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,26173,11,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,11,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (768,26173,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,26173,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (768,26173,13,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,13,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (768,26173,14,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,14,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,26173,15,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26173,15,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (768,26173,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B138
