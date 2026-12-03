import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0131B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 12, 1, 7, 8, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (131,2644,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨24651442413520896,[0, 5, 2, 6, 1, 3, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47406151624407040,[0, 5, 2, 6, 1, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 1, 3, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RRL : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨24651442413520896,[0, 5, 2, 6, 1, 3, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47406151624407040,[0, 5, 2, 6, 1, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR01RRR : native3View.lookup (131,2682,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2682,0,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (131,2682,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02LLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 5, 6, 12, 1, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨3860956875254528,[0, 5, 1, 10]⟩,.terminal⟩,⟨⟨68196637162673408,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨3860956875254528,[0, 5, 1, 10]⟩,.terminal⟩,⟨⟨68196637162673408,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 6, 12, 1, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨3860956875254528,[0, 5, 1, 10]⟩,.terminal⟩,⟨⟨68196637162673408,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨3860956875254528,[0, 5, 1, 10]⟩,.terminal⟩,⟨⟨68196637162673408,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (131,2807,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR03LL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 12, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨3860956875254528,[0, 5, 1, 10]⟩,.terminal⟩,⟨⟨68196637162673408,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (131,2807,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (131,2811,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (131,2811,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (131,2811,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (131,2811,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (131,2811,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 9, 10, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (131,2811,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 7, 8, 10, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (0,0) .done .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (131,2811,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (131,2811,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 9, 7, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (131,2811,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 9, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (131,2811,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 9, 7, 8, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done) .done)) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (131,2811,7,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,7,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7, 10, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (131,2811,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 9, 10, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 9, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (131,2811,8,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,8,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 9, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (131,2811,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (131,2811,9,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,9,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (131,2811,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (131,2811,10,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,10,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 9, 7, 10, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (131,2811,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (131,2811,11,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,2811,11,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7, 10, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(42445426512170641,56593902016227522),(219301370312881648,226375608064910089),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (131,2811,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 10, 8, 11]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 10]⟩,.terminal⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 10]⟩,.terminal⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (131,2852,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR13LLL : native3View.lookup (131,3059,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3059,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (131,3059,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3059,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (131,3059,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3059,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (131,3059,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3059,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (131,3059,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3059,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (131,3059,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(215764251436867428,219301370312881648),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 1, 10]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 3, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (131,3059,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 12, 1, 7, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨1915326590975488,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩,⟨⟨16136311365822464,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨36493243581663488,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨17512712499466496,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (131,3073,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3073,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (131,3073,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(131,3073,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨1915326590975488,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩,⟨⟨16136311365822464,[11, 2, 12, 1, 10]⟩,.terminal⟩,⟨⟨36493243581663488,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨17512712499466496,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (131,3073,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0131B009
