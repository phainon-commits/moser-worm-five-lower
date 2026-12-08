import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0894B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12317084852943830),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨4777788042809344,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨39499035569070592,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨27780770426048000,[6, 1, 11, 8, 4, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12753732976111402),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨16745070388432896,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨55312523649495040,[5, 0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,12096127446585928),(1359848396685639,2719696793371278),(0,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,11419430257520104),(0,1359848396685639),(1076360310941548,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 8, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR04 : Box := [(11790396253380733,12969435878718806),(385545957485549994,389083076361564214),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,2690900777353871)]
def boxR04L : Box := [(11790396253380733,12969435878718806),(385545957485549994,389083076361564214),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,2421810699618484)]
def boxR04LL : Box := [(11790396253380733,12969435878718806),(385545957485549994,389083076361564214),(7074237752028440,7958517471031995),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,2421810699618484)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR04LR : Box := [(11790396253380733,12969435878718806),(385545957485549994,389083076361564214),(7958517471031995,8842797190035550),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,2421810699618484)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 1]⟩,.terminal⟩] .done
def boxR04R : Box := [(11790396253380733,12969435878718806),(385545957485549994,389083076361564214),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2421810699618484,2690900777353871)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 1]⟩,.terminal⟩] .done
def boxR05 : Box := [(9432317002704587,10611356628042660),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(16700502501522227,17678029156913308),(6631606656226404,7213002633145487),(10299872139528757,10878787173485113),(10763603109415485,10806996913121067),(2719696793371278,3399620991714097),(2152720621883097,3229080932824645)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨45476661770283520,[4, 0, 2, 10, 3, 11]⟩,.terminal⟩,⟨⟨25758612275533568,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨822319992110848,[4, 0, 9, 2, 3, 11]⟩,.terminal⟩] .done
def boxR06 : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12193294950418253),(5439393586742556,10878787173485113),(12916323731298582,14536243297105837),(2719696793371278,5439393586742556),(0,2152720621883097)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 3, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12690656640594362),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9850271663832869),(5439393586742556,8159090380113834),(10507219307524776,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,6799241983428195),(0,4305441243766194)]
def boxR09L : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,6119317785085375),(0,4305441243766194)]
def boxR09LL : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,5779355685913965),(0,4305441243766194)]
def boxR09LLL : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,5779355685913965),(0,2152720621883097)]
def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done
def boxR09LLR : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,5779355685913965),(2152720621883097,4305441243766194)]
def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 8, 4, 5]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done
def boxR09LR : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5779355685913965,6119317785085375),(0,4305441243766194)]
def ruleR09LR : FullHigh.Rule := .corner [⟨⟨39464787377129728,[4, 0, 2, 10, 3, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30873145275379456,[0, 2, 1, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1300739212601600,[4, 0, 9, 2, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨418922172817152,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR09R : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(6119317785085375,6799241983428195),(0,4305441243766194)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨39464787377129728,[4, 0, 2, 10, 3, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30873145275379456,[0, 2, 1, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1300739212601600,[4, 0, 9, 2, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨418922172817152,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,11904496039849582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,11964435708298151),(13598483966856391,16318180760227669),(12916323731298582,15569872734206954),(5439393586742556,6799241983428195),(185688816956038,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,11623862695837289),(10878787173485113,13598483966856391),(12916323731298582,15045013145570031),(5439393586742556,6799241983428195),(0,4305441243766194)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,11593835575825744),(16318180760227669,21757574346970226),(12916323731298582,16091201500736019),(5439393586742556,8159090380113834),(1322229468710243,4305441243766194)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨52239816416174336,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨19817777621753600,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR14 : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,15917034942063990),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14131551275742205),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done
def boxR15 : Box := [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,14704714672542453),(13338446484659989,16020041744319803),(0,3955440936277350),(2152720621883097,3229080932824645)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 11, 8]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09LLL,boxR09LLL),(ruleR09LLR,boxR09LLR),(ruleR09LR,boxR09LR),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((894,1280,9,0),boxR00),((894,1280,13,0),boxR01),((894,1697,4,0),boxR02),((894,1857,3,0),boxR03),((894,2032,0,0),boxR04),((894,2527,0,0),boxR05),((894,2596,4,0),boxR06),((894,2596,5,0),boxR07),((894,2625,1,0),boxR08),((894,3461,0,0),boxR09),((894,3461,10,0),boxR10),((894,3462,0,0),boxR11),((894,3462,1,0),boxR12),((894,3462,2,0),boxR13),((894,4184,0,0),boxR14),((894,4579,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 894 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 894 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (894,1280,9,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (894,1280,13,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (894,1697,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (894,1857,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (894,2032,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (894,2527,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (894,2596,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (894,2596,5,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (894,2625,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit
theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right
theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (894,3461,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (894,3461,10,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (894,3462,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (894,3462,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (894,3462,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (894,4184,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (894,4579,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0894B000
