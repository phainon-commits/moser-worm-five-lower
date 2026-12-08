import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def boxR00L : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def boxR00LL : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨39330935622025984,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨21853763974987008,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨10872894440914944,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR00LR : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def boxR00LRL : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR00LRR : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]
def boxR00R : Box := [(70742377520284405,75458536021636699),(159170349420639905,162707468296654125),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR01RR : Box := [(66026219018932111,75458536021636699),(162707468296654125,169781706048682566),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RLR : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02RR : Box := [(66026219018932111,75458536021636699),(162707468296654125,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR03L : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨55864131896286976,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13508178942993664,[8, 1, 11, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2685283198647296,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR03RL : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR03RLL : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR03RLR : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨55864131896286976,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13508178942993664,[8, 1, 11, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2685283198647296,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR03RRL : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR03RRR : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨55864131896286976,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13508178942993664,[8, 1, 11, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2685283198647296,[6, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RLR,boxR03RLR),(ruleR03RRR,boxR03RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((256,13226,1,0),boxR00),((256,13230,0,0),boxR01),((256,13230,1,0),boxR02),((256,13523,0,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((256,13226,2,0),boxR00LRL),((256,13226,3,0),boxR00LRR),((256,13230,0,0),boxR02RLL),((256,13230,1,0),boxR02RLR),((256,13523,0,0),boxR03RLL),((256,13523,1,0),boxR03RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 256 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 256 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 256 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 256 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (256,13226,2,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13226,2,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (256,13226,3,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13226,3,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (256,13226,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (256,13230,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem exactR02RLL : native3View.lookup (256,13230,0,0) = some boxR02RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13230,0,0),boxR02RLL,exactR02RLL,hit⟩
theorem exactR02RLR : native3View.lookup (256,13230,1,0) = some boxR02RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13230,1,0),boxR02RLR,exactR02RLR,hit⟩
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (256,13230,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem exactR03RLL : native3View.lookup (256,13523,0,0) = some boxR03RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13523,0,0),boxR03RLL,exactR03RLL,hit⟩
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem exactR03RRL : native3View.lookup (256,13523,1,0) = some boxR03RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,13523,1,0),boxR03RRL,exactR03RRL,hit⟩
theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (256,13523,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0256B061
