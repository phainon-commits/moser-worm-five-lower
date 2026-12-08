import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0113B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(65731459112597592,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7977381664364481),(3399620991714097,4079545190056917),(-1076360310941549,-941815272073856)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(65436699206263074,65731459112597592),(90196531338362613,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,16658142859399078),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7965051168872711),(3399620991714097,4079545190056917),(-1076360310941549,-941815272073856)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(64847179393594037,66026219018932111),(91965090776369723,95502209652383943),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6098976376648432,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7581933191164034),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]
def boxR03L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨15795616204676096,[1, 11, 7, 12, 0, 5]⟩,.terminal⟩,⟨⟨32586863632379904,[1, 11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨13426234523888384,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨10248879676983552,[2, 1, 11, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]
def boxR03RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done
def boxR03RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨15795616204676096,[1, 11, 7, 12, 0, 5]⟩,.terminal⟩,⟨⟨32586863632379904,[1, 11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨13426234523888384,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨10248879676983552,[2, 1, 11, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04 : Box := [(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7881916160903333,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6599884021027147),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(64847179393594037,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done))
def boxR06 : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-8961911056888155,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5607506115360863),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13191729296863424,-12916323731298583),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21278926013965768),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-12981871642291125,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-399524050719231)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((113,5522,0,0),boxR00),((113,5522,1,0),boxR01),((113,5525,0,0),boxR02),((113,5550,0,0),boxR03),((113,5723,6,0),boxR04),((113,5766,0,0),boxR05),((113,6037,2,0),boxR06),((113,6178,2,0),boxR07),((113,6626,1,0),boxR08),((113,6652,3,0),boxR09)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 113 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 113 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (113,5522,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (113,5522,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (113,5525,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (113,5550,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (113,5723,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (113,5766,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (113,6037,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (113,6178,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (113,6626,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (113,6652,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
end FifthStrict.CloudMiddle.LateFirstP0113B010
