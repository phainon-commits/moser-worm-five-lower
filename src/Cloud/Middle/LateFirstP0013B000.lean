import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0013B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,1452062121071842),(-21757574346970227,-19037877553598949),(4407708263528583,6458161865649291),(-5439393586742557,-4759469388399738),(-5381801554707744,-4305441243766195)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 6, 4, 7, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR01 : Box := [(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7306466376644262),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]
def boxR01L : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7306466376644262),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(11790396253380733,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7306466376644262),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]
def boxR02L : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-5381801554707744)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(10611356628042660,12379916066049770),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RLR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLRL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLRLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLRLLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(0,2075720237182137),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLRLLLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(0,2075720237182137),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLRLLLLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(0,2075720237182137),(-21757574346970227,-16318180760227671),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 4, 7, 12]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done
def boxR02RLRLLLLR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(0,2075720237182137),(-16318180760227671,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def boxR02RLRLLLLRL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(0,1037860118591068),(-16318180760227671,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def boxR02RLRLLLLRR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(1037860118591068,2075720237182137),(-16318180760227671,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RLRLLLR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-19037877553598949,-16318180760227671),(0,2075720237182137),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RLRLLR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(2075720237182137,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RLRLR : Box := [(2358079250676146,4716158501352293),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RLRR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(337162526535047,3652071259618270),(-21757574346970227,-16318180760227671),(8610882487532388,10577692355069811),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(147089004981801,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,11459958330710797),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-15175002883486631),(2937928621234695,3386665846954012),(-18885537351451634,-16318180760227671),(8610882487532388,10517354208126211),(-5439393586742557,0),(-3074311308894342,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(349073646829516,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(1179039625338073,2358079250676146),(99039328528398163,106113566280426603),(8842797190035550,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(8610882487532388,11686235749236519),(-10878787173485114,-5439393586742557),(-1614540466412324,-1076360310941549)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR08 : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,9898047289831896),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2246288848893227,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10834494811581880),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done)
def boxR10 : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10651441140839809),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)
def boxR11 : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,11678783552861117),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 8]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done
def boxR12 : Box := [(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(8610882487532388,11180770462034904),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 8]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR13 : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,7630564861380233),(-16318180760227671,-10878787173485114),(6194400086705038,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨5714668146734336,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17911847494110208,[5, 1, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨48431078397083392,[4, 12, 9, 2, 5, 1]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLRLLLLL,boxR02RLRLLLLL),(ruleR02RLRLLLLRL,boxR02RLRLLLLRL),(ruleR02RLRLLLLRR,boxR02RLRLLLLRR),(ruleR02RLRLLLR,boxR02RLRLLLR),(ruleR02RLRLLR,boxR02RLRLLR),(ruleR02RLRLR,boxR02RLRLR),(ruleR02RLRR,boxR02RLRR),(ruleR02RR,boxR02RR),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((13,114,0,0),boxR00),((13,114,1,0),boxR01),((13,260,0,0),boxR02),((13,424,1,0),boxR03),((13,424,2,0),boxR04),((13,424,3,0),boxR05),((13,424,4,0),boxR06),((13,479,0,0),boxR07),((13,786,2,0),boxR08),((13,786,4,0),boxR09),((13,786,7,0),boxR10),((13,799,1,0),boxR11),((13,799,2,0),boxR12),((13,804,4,0),boxR13)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 13 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 13 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (13,114,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (13,114,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit
theorem geometryR02RLRLLLLL : EfficientHigh.check ruleR02RLRLLLLL boxR02RLRLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLL boxR02RLRLLLLL).symm.trans geometryR02RLRLLLLL) hit
theorem geometryR02RLRLLLLRL : EfficientHigh.check ruleR02RLRLLLLRL boxR02RLRLLLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLRL boxR02RLRLLLLRL).symm.trans geometryR02RLRLLLLRL) hit
theorem geometryR02RLRLLLLRR : EfficientHigh.check ruleR02RLRLLLLRR boxR02RLRLLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RLRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLRR boxR02RLRLLLLRR).symm.trans geometryR02RLRLLLLRR) hit
theorem areaR02RLRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLLLR 4 hit with left | right
  · exact areaR02RLRLLLLRL p w left
  · exact areaR02RLRLLLLRR p w right
theorem areaR02RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLLL 5 hit with left | right
  · exact areaR02RLRLLLLL p w left
  · exact areaR02RLRLLLLR p w right
theorem geometryR02RLRLLLR : EfficientHigh.check ruleR02RLRLLLR boxR02RLRLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLR boxR02RLRLLLR).symm.trans geometryR02RLRLLLR) hit
theorem areaR02RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLL 3 hit with left | right
  · exact areaR02RLRLLLL p w left
  · exact areaR02RLRLLLR p w right
theorem geometryR02RLRLLR : EfficientHigh.check ruleR02RLRLLR boxR02RLRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLR boxR02RLRLLR).symm.trans geometryR02RLRLLR) hit
theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLL 4 hit with left | right
  · exact areaR02RLRLLL p w left
  · exact areaR02RLRLLR p w right
theorem geometryR02RLRLR : EfficientHigh.check ruleR02RLRLR boxR02RLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLR boxR02RLRLR).symm.trans geometryR02RLRLR) hit
theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 0 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right
theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 3 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (13,260,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (13,424,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (13,424,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (13,424,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (13,424,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (13,479,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (13,786,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (13,786,4,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (13,786,7,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (13,799,1,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (13,799,2,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (13,804,4,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
end FifthStrict.CloudMiddle.LateFirstP0013B000
