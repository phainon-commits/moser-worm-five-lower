import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(1464720478616484,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (783,1870,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16084991577281830,-13598483966856393),(12943134920888214,15069044353181679),(-2719696793371279,0),(245689013783599,3455206309826949)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (783,1870,10,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(68622608530139,3457097821670444)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (783,1870,13,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(12916323731298582,13130275698364118),(-15053648527639536,-13598483966856393),(15069044353181679,15587265275679889),(-5439393586742557,-3981536593958185),(4305441243766194,5176149901899437)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (783,1873,13,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-18048760614350851,-17678029156913310),(12916323731298582,13130275698364118),(-13598483966856393,-12822085368663899),(15069044353181679,15404234663367909),(-5439393586742557,-4523868707997424),(4305441243766194,4870200563373799)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨19049917641949696,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨1870848961340928,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨51136827434637312,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (783,1873,14,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(7626764543870672,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,14775642403505866),(-2719696793371279,0),(4305441243766194,6056275046421556)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 7, 8, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (783,2018,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7390807628737834,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(2270333747447743,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (783,2018,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21716069893380321,-19037877553598949),(10763603109415485,12426956110605042),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,6103329375904264)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨31215431289309440,[2, 1, 7, 4, 8]⟩,.terminal⟩,⟨⟨40842162748618496,[2, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (783,2034,13,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-17246666638412403),(10763603109415485,11695908760660170),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,-1147855855745980),(4305441243766194,5195145004263775)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8, 2]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (783,2034,15,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16502034990839502),(10763603109415485,12081124334931291),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,-495138713400039),(4305441243766194,5548042747608885)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (783,2043,15,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12651330488072222),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-2719696793371279,-86927399143594),(0,3152101084537987)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (783,2053,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(7074237752028440,9432317002704587),(438602740625763297,440371300063770407),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12587538620646385),(-19037877553598949,-18357953355256130),(14530864197710904,15069044353181679),(-2719696793371279,0),(4305441243766194,5995529053495702)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨58722466855896576,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨13335127182031360,[2, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (783,2053,15,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(445676978377791737,449214097253805957),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13826376556352475),(-13598483966856393,-12009077549532468),(12916323731298582,13998185639544927),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 6, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (783,2110,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (783,2235,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (783,2235,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨60403754686658048,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨11653839351269888,[2, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (783,2237,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B003
