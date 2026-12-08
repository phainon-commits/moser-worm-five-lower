import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0364B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4812519179922377,5956339810402235),(-1359848396685640,0),(-1069031333051951,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done
def boxR01 : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4805547607699208,5976936032506096),(-1359848396685640,0),(-1102788154130899,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done
def boxR02 : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(2849737331891675,5439393586742556),(4658805199744729,5981688951408837),(-1359848396685640,0),(-1058405720235119,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4642729150514867,5998253551126276),(-1359848396685640,0),(-1090306337691650,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨44102473237614592,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27955120800313344,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(5977220660002545,8610882487532388),(-5439393586742557,-2719696793371279),(-269090077735388,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨38083537485446912,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨14368374419432448,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨13483166945728000,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6122515187320576,[0, 9, 10, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def boxR06 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(0,5439393586742556),(6458161865649291,6772844584572327),(0,5439393586742556),(5778797104452183,8610882487532388),(-10878787173485114,-5439393586742557),(-538180155470775,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done
def boxR07 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨20725889294077184,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨51331704743850752,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR08 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4781637456845542,8610882487532388),(-10878787173485114,-5439393586742557),(-1614540466412324,-1076360310941549)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨12560747170341888,[9, 5, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨59496846867586048,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)
def boxR09 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4448665799979741,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨12149386281953792,[9, 5, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨59908207755974144,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨21474227142618368,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨50583366895309568,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,5439393586742556),(4305441243766194,8325211597120904),(5439393586742556,10878787173485113),(5081348048879377,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨61178396999496448,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10879197038431488,[12, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(7090898157744455,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def boxR13L : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def boxR13LL : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def boxR13LLL : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR13LLR : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 3, 1]⟩,.terminal⟩] .done
def boxR13LR : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def boxR13LRL : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done
def boxR13LRR : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(5381801554707742,5919981710178516),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨3318509205351424,[0, 9, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨67794185842985984,[4, 0, 9, 2, 10, 3, 1]⟩,.terminal⟩,⟨⟨944898989590528,[0, 9, 5, 3, 1, 4]⟩,.terminal⟩] .done
def boxR13R : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5919981710178516,6458161865649291),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(-679924198342820,0),(-134545038867694,0)]
def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13LLL,boxR13LLL),(ruleR13LLR,boxR13LLR),(ruleR13LRL,boxR13LRL),(ruleR13LRR,boxR13LRR),(ruleR13R,boxR13R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((364,189,0,0),boxR00),((364,189,2,0),boxR01),((364,190,0,0),boxR02),((364,190,1,0),boxR03),((364,206,1,0),boxR04),((364,863,0,0),boxR05),((364,905,1,0),boxR06),((364,905,3,0),boxR07),((364,907,0,0),boxR08),((364,907,1,0),boxR09),((364,907,3,0),boxR10),((364,907,5,0),boxR11),((364,1043,5,0),boxR12),((364,1067,0,0),boxR13)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 364 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 364 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (364,189,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (364,189,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (364,190,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (364,190,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (364,206,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (364,863,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (364,905,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (364,905,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (364,907,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (364,907,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (364,907,3,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (364,907,5,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (364,1043,5,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit
theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit
theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right
theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit
theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit
theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right
theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (364,1067,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
end FifthStrict.CloudMiddle.LateFirstP0364B000
