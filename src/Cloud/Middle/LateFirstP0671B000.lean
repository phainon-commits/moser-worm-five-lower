import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0671B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(0,5439393586742556),(13390898648512077,16510096794460466)]
def boxR00L : Box := [(0,9432317002704587),(307729342213237151,308613621932240706),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(0,5439393586742556),(13390898648512077,16510096794460466)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(0,5439393586742556),(13390898648512077,16510096794460466)]
def boxR00RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(0,2719696793371278),(13390898648512077,16510096794460466)]
def boxR00RLL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-14158273474203201),(14530864197710904,15069044353181679),(0,2719696793371278),(13390898648512077,16510096794460466)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done
def boxR00RLR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-14158273474203201,-11998366188178730),(14530864197710904,15069044353181679),(0,2719696793371278),(13390898648512077,16510096794460466)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def boxR00RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-14158273474203201),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def boxR00RRLL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-14158273474203201),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def ruleR00RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 5]⟩,.terminal⟩] .done
def boxR00RRLR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-14158273474203201),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 4]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-14158273474203201,-11998366188178730),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def boxR00RRRL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-14158273474203201,-11998366188178730),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 5]⟩,.terminal⟩] .done
def boxR00RRRR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-14158273474203201,-11998366188178730),(14530864197710904,15069044353181679),(2719696793371278,5439393586742556),(13390898648512077,16510096794460466)]
def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,15223795242137534),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,16767190363652449)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨22210466643107328,[2, 12, 1, 10, 4]⟩,.terminal⟩,⟨⟨28172171156159744,[2, 0, 1, 10, 4]⟩,.terminal⟩,⟨⟨21674956238660864,[2, 0, 12, 1, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(4305441243766194,8304069899030176),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(1566342582912233,5439393586742556),(10719516111655259,12916323731298582)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(1580099098190014,5439393586742556),(10736706171288948,12916323731298582)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,4716158501352293),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR05L : Box := [(0,2358079250676146),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR05LL : Box := [(0,2358079250676146),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]
def boxR05LLL : Box := [(0,1179039625338073),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR05LLR : Box := [(1179039625338073,2358079250676146),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,679924198342819),(2152720621883097,4305441243766194)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(0,2358079250676146),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(679924198342819,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(2358079250676146,4716158501352293),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLL,boxR00RLL),(ruleR00RLR,boxR00RLR),(ruleR00RRLL,boxR00RRLL),(ruleR00RRLR,boxR00RRLR),(ruleR00RRRL,boxR00RRRL),(ruleR00RRRR,boxR00RRRR),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05LLL,boxR05LLL),(ruleR05LLR,boxR05LLR),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((671,316,0,0),boxR00),((671,322,4,0),boxR01),((671,441,2,0),boxR02),((671,459,1,0),boxR03),((671,459,3,0),boxR04),((671,761,5,0),boxR05)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 671 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 671 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RRLL : EfficientHigh.check ruleR00RRLL boxR00RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLL boxR00RRLL).symm.trans geometryR00RRLL) hit
theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 0 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right
theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit
theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 0 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (671,316,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (671,322,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (671,441,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (671,459,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (671,459,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (671,761,5,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
end FifthStrict.CloudMiddle.LateFirstP0671B000
