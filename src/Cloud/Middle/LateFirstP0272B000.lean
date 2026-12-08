import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0272B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-13992684042240132,-13454503886769358),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8541853474171875,-4305441243766195)]
def boxR00L : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-13992684042240132,-13454503886769358),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8541853474171875,-4305441243766195)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-13992684042240132,-13454503886769358),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8541853474171875,-4305441243766195)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,-1957488497172675),(-14972156432814223,-12916323731298583),(-8204028738347619,-5439393586742557),(-15639568280312319,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def boxR02L : Box := [(56593902016227524,57772941641565597),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RL : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR02RR : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RRL : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done
def boxR02RRR : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-10225422953944712),(-16318180760227671,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def boxR03L : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-16318180760227671,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def boxR03LL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-16318180760227671,-13598483966856393),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def boxR03LRL : Box := [(57772941641565597,58362461454234633),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03LRR : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def boxR03LRRL : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,-2029187964968235)]
def ruleR03LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR03LRRR : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-2029187964968235,0)]
def ruleR03LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR03R : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-16318180760227671,-10878787173485114),(-12916323731298583,-9358252323678730),(0,2719696793371278),(-4058375929936470,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def boxR04 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17040516347053356,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨29456568476140800,[0, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨42601025561787136,[0, 8, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-6458161865649292,-5919981710178518),(-10878787173485114,-5439393586742557),(-11489287212636114,-8610882487532389),(0,2719696793371278),(-4125272038513462,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11836848370566775,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12895315339756825,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨29804450614552832,[0, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨42253143423375104,[0, 8, 10, 1, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12895956652343763,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def boxR08L : Box := [(56593902016227524,57772941641565597),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12895956652343763,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08R : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12895956652343763,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def boxR08RL : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-12895956652343763,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR08RR : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-12895956652343763,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,11495636347046215),(-8159090380113836,-5939561199630502),(-14399849080231145,-12916323731298583),(-7663595341911279,-5439393586742557),(-16147983605413846,-14735234666497216),(0,1359848396685639),(-4305441243766195,-3219614006119942)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨49339998553204736,[10, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15870380911181568,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨292752582241024,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6554461991300608,[0, 9, 2, 1, 11]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR02RRR,boxR02RRR),(ruleR03LL,boxR03LL),(ruleR03LRL,boxR03LRL),(ruleR03LRRL,boxR03LRRL),(ruleR03LRRR,boxR03LRRR),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08RL,boxR08RL),(ruleR08RR,boxR08RR),(ruleR09,boxR09)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((272,295,1,0),boxR00),((272,295,2,0),boxR01),((272,316,17,0),boxR02),((272,322,3,0),boxR03),((272,333,5,0),boxR04),((272,356,0,0),boxR05),((272,364,1,0),boxR06),((272,364,4,0),boxR07),((272,364,6,0),boxR08),((272,709,0,0),boxR09)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 272 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 272 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (272,295,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (272,295,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (272,316,17,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit
theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit
theorem geometryR03LRRL : EfficientHigh.check ruleR03LRRL boxR03LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRL boxR03LRRL).symm.trans geometryR03LRRL) hit
theorem geometryR03LRRR : EfficientHigh.check ruleR03LRRR boxR03LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRR boxR03LRRR).symm.trans geometryR03LRRR) hit
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 8 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (272,322,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (272,333,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (272,356,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (272,364,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (272,364,4,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit
theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (272,364,6,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (272,709,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
end FifthStrict.CloudMiddle.LateFirstP0272B000
