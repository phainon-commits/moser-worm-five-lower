import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0911B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00L : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨39970526302661376,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨32087067735266560,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done
def boxR00R : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00RL : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,225491328345906533),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨39970526302661376,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨32087067735266560,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done
def boxR00RR : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(225491328345906533,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00RRL : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(225491328345906533,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-6119317785085377,-5779355685913967),(4305441243766194,8610882487532388)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨39970526302661376,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨32087067735266560,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(225491328345906533,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-5779355685913967,-5439393586742557),(4305441243766194,8610882487532388)]
def boxR00RRRL : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(225491328345906533,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-5779355685913967,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 12, 1, 9, 7, 4, 8, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00RRRR : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(225491328345906533,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10249548557004549,12916323731298582),(-5779355685913967,-5439393586742557),(6458161865649291,8610882487532388)]
def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 9, 4, 8, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-23117422743655867,-21757574346970227),(10763603109415485,11301783264886259),(-21757574346970227,-19037877553598949),(12916323731298582,15191091903083421),(-5439393586742557,-2719696793371279),(5123854823602350,8610882487532388)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8]⟩,.terminal⟩] .done
def boxR02 : Box := [(4716158501352293,5895198126690366),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,6807796120560424),(-13598483966856393,-10878787173485114),(5884423449248620,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 12, 1, 7, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨70610515180317440,[12, 1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨546718356026112,[0, 2, 12, 1, 7, 4]⟩,.terminal⟩,⟨⟨900360501584384,[0, 2, 12, 1, 7, 8]⟩,.terminal⟩] (.branch (0,3) .done .done)
def boxR04 : Box := [(4716158501352293,9432317002704587),(445676978377791737,452751216129820178),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨70610515180317440,[12, 1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨558273741281024,[0, 2, 12, 1, 7, 4]⟩,.terminal⟩,⟨⟨888805116329472,[0, 2, 12, 1, 7, 8]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,1179039625338073),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12111692607474061),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 8]⟩,(.rotate 5 .terminal)⟩] .done
def boxR06 : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(9181634837236127,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 12, 1, 7, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-16318180760227671,-14664458256481283),(10763603109415485,11588545827847419),(-12603371115208399,-10878787173485114),(10911256325358603,12257025568889158),(-3747339325271754,0),(3402094098413472,4305441243766194)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 7, 4, 8, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,16395394075119012),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def boxR08L : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,16395394075119012),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 6, 12, 1, 9, 8, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) .done .done))
def boxR08R : Box := [(2358079250676146,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,16395394075119012),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(4716158501352293,7074237752028440),(431528502873734856,438602740625763297),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(5105547150685134,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,14105003096370811),(-5439393586742557,0),(6458161865649291,8610882487532388)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 8, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(4716158501352293,9432317002704587),(424454265121706416,431528502873734856),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR10L : Box := [(4716158501352293,9432317002704587),(424454265121706416,431528502873734856),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR10R : Box := [(4716158501352293,9432317002704587),(424454265121706416,431528502873734856),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR10RL : Box := [(4716158501352293,7074237752028440),(424454265121706416,431528502873734856),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def boxR10RLL : Box := [(4716158501352293,7074237752028440),(424454265121706416,431528502873734856),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR10RLR : Box := [(4716158501352293,7074237752028440),(424454265121706416,431528502873734856),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done
def boxR10RR : Box := [(7074237752028440,9432317002704587),(424454265121706416,431528502873734856),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(224607048626902978,226375608064910089),(-10878787173485114,-9518938776799475),(10763603109415485,11301783264886259),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7971129226929811)]
def boxR11L : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(224607048626902978,226375608064910089),(-10878787173485114,-9518938776799475),(10763603109415485,11032693187150872),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7971129226929811)]
def boxR11LL : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(224607048626902978,225491328345906533),(-10878787173485114,-9518938776799475),(10763603109415485,11032693187150872),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7971129226929811)]
def ruleR11LL : FullHigh.Rule := .corner [⟨⟨51925084890772224,[12, 1, 9, 4, 10, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20132509147155712,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR11LR : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(225491328345906533,226375608064910089),(-10878787173485114,-9518938776799475),(10763603109415485,11032693187150872),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7971129226929811)]
def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR11R : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(224607048626902978,226375608064910089),(-10878787173485114,-9518938776799475),(11032693187150872,11301783264886259),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7971129226929811)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨51925084890772224,[12, 1, 9, 4, 10, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20132509147155712,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(9432317002704587,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,205152894808824767),(-21757574346970227,-21280155316520054),(12916323731298582,13132520292418399),(-22471129715962391,-21757574346970227),(12501082478167797,14606927473401402),(-1793927126193805,0),(12519495355172309,12916323731298582)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRRL,boxR00RRRL),(ruleR00RRRR,boxR00RRRR),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09,boxR09),(ruleR10L,boxR10L),(ruleR10RLL,boxR10RLL),(ruleR10RLR,boxR10RLR),(ruleR10RR,boxR10RR),(ruleR11LL,boxR11LL),(ruleR11LR,boxR11LR),(ruleR11R,boxR11R),(ruleR12,boxR12)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((911,260,0,0),boxR00),((911,599,1,0),boxR01),((911,1464,0,0),boxR02),((911,1665,3,0),boxR03),((911,1665,4,0),boxR04),((911,1704,0,0),boxR05),((911,2417,4,0),boxR06),((911,2417,7,0),boxR07),((911,2535,1,0),boxR08),((911,2671,0,0),boxR09),((911,2672,2,0),boxR10),((911,2878,0,0),boxR11),((911,3370,1,0),boxR12)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 911 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 911 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit
theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit
theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 8 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (911,260,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (911,599,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (911,1464,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (911,1665,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (911,1665,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (911,1704,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (911,2417,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (911,2417,7,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (911,2535,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (911,2671,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit
theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit
theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right
theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (911,2672,2,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit
theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (911,2878,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (911,3370,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
end FifthStrict.CloudMiddle.LateFirstP0911B000
