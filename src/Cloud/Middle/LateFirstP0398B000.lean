import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0398B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,225491328345906533),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨39585462618984704,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16774489928876800,[1, 4, 10, 11, 2, 3, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15697641490066432,[1, 4, 10, 11, 2, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5381801554707742,5919981710178516),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨39585462618984704,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16774489928876800,[1, 4, 10, 11, 2, 3, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15697641490066432,[1, 4, 10, 11, 2, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5919981710178516,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)]

def boxR00RRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5919981710178516,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5779355685913967),(4305441243766194,8525505047236550)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨39585462618984704,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16774489928876800,[1, 4, 10, 11, 2, 3, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15697641490066432,[1, 4, 10, 11, 2, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5919981710178516,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-5779355685913967,-5439393586742557),(4305441243766194,8525505047236550)]

def boxR00RRRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5919981710178516,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-5779355685913967,-5439393586742557),(4305441243766194,6415473145501372)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7, 11]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(225491328345906533,226375608064910089),(-24477271140341506,-21757574346970227),(5919981710178516,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-5779355685913967,-5439393586742557),(6415473145501372,8525505047236550)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 4, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (398,200,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11575764251816972),(-21757574346970227,-16318180760227671),(12916323731298582,15573735741823327),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (398,417,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6484630781667243,8610882487532388),(-16318180760227671,-11394375832073116),(10455690201452313,12877835608595105),(-8159090380113836,-5439393586742557),(5298996570519057,8610882487532388)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨14274756186595584,[4, 11, 2, 3, 12, 1]⟩,.terminal⟩,⟨⟨40037812554046976,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17745025297285376,[2, 3, 1, 4, 11]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (398,618,8,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,11222419030812886),(-21757574346970227,-16318180760227671),(9679356815382426,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (398,967,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(4305441243766194,7794841764267901),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (398,1416,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨30386908746289408,[9, 4, 11, 2, 3, 12, 1]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨35828560284287232,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2950443461658112,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨2891681545693184,[4, 2, 3, 12, 1, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 4, 11]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (398,1428,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23797346941998687,-23117422743655867),(10763603109415485,11729983355728826),(-19037877553598949,-16318180760227671),(10386947977316070,12916323731298582),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 5, 12, 1, 9, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (398,1507,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LRLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 12, 1, 4, 11, 0]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLL : EfficientHigh.check ruleR07LRLL boxR07LRLL = true := by decide +kernel

theorem areaR07LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLL boxR07LRLL).symm.trans geometryR07LRLL) hit

def boxR07LRLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LRLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,8610882487532388)]

def ruleR07LRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRL : EfficientHigh.check ruleR07LRLRL boxR07LRLRL = true := by decide +kernel

theorem areaR07LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRL boxR07LRLRL).symm.trans geometryR07LRLRL) hit

def boxR07LRLRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,8610882487532388)]

def boxR07LRLRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,217532810874874538),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,8610882487532388)]

def ruleR07LRLRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRL : EfficientHigh.check ruleR07LRLRRL boxR07LRLRRL = true := by decide +kernel

theorem areaR07LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRL boxR07LRLRRL).symm.trans geometryR07LRLRRL) hit

def boxR07LRLRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,8610882487532388)]

def boxR07LRLRRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,8610882487532388)]

def ruleR07LRLRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRL : EfficientHigh.check ruleR07LRLRRRL boxR07LRLRRRL = true := by decide +kernel

theorem areaR07LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRL boxR07LRLRRRL).symm.trans geometryR07LRLRRRL) hit

def boxR07LRLRRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,8610882487532388)]

def boxR07LRLRRRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]

def ruleR07LRLRRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRL : EfficientHigh.check ruleR07LRLRRRRL boxR07LRLRRRRL = true := by decide +kernel

theorem areaR07LRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRL boxR07LRLRRRRL).symm.trans geometryR07LRLRRRRL) hit

def boxR07LRLRRRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR07LRLRRRRRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR07LRLRRRRRLL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,218417090593878093),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR07LRLRRRRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRRLL : EfficientHigh.check ruleR07LRLRRRRRLL boxR07LRLRRRRRLL = true := by decide +kernel

theorem areaR07LRLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRLL boxR07LRLRRRRRLL).symm.trans geometryR07LRLRRRRRLL) hit

def boxR07LRLRRRRRLR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR07LRLRRRRRLRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388)]

def ruleR07LRLRRRRRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRRLRL : EfficientHigh.check ruleR07LRLRRRRRLRL boxR07LRLRRRRRLRL = true := by decide +kernel

theorem areaR07LRLRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRLRL boxR07LRLRRRRRLRL).symm.trans geometryR07LRLRRRRRLRL) hit

def boxR07LRLRRRRRLRR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR07LRLRRRRRLRRL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-679924198342820,0),(4305441243766194,8610882487532388)]

def ruleR07LRLRRRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 4, 11, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRRLRRL : EfficientHigh.check ruleR07LRLRRRRRLRRL boxR07LRLRRRRRLRRL = true := by decide +kernel

theorem areaR07LRLRRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRLRRL boxR07LRLRRRRRLRRL).symm.trans geometryR07LRLRRRRRLRRL) hit

def boxR07LRLRRRRRLRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR07LRLRRRRRLRRRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-679924198342820,-339962099171410),(4305441243766194,8610882487532388)]

def ruleR07LRLRRRRRLRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRRLRRRL : EfficientHigh.check ruleR07LRLRRRRRLRRRL boxR07LRLRRRRRLRRRL = true := by decide +kernel

theorem areaR07LRLRRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRLRRRL boxR07LRLRRRRRLRRRL).symm.trans geometryR07LRLRRRRRLRRRL) hit

def boxR07LRLRRRRRLRRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-339962099171410,0),(4305441243766194,8610882487532388)]

def boxR07LRLRRRRRLRRRRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-339962099171410,0),(4305441243766194,6458161865649291)]

def ruleR07LRLRRRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRRLRRRRL : EfficientHigh.check ruleR07LRLRRRRRLRRRRL boxR07LRLRRRRRLRRRRL = true := by decide +kernel

theorem areaR07LRLRRRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRLRRRRL boxR07LRLRRRRRLRRRRL).symm.trans geometryR07LRLRRRRRLRRRRL) hit

def boxR07LRLRRRRRLRRRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-339962099171410,0),(6458161865649291,8610882487532388)]

def ruleR07LRLRRRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR07LRLRRRRRLRRRRR : EfficientHigh.check ruleR07LRLRRRRRLRRRRR boxR07LRLRRRRRLRRRRR = true := by decide +kernel

theorem areaR07LRLRRRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRLRRRRR boxR07LRLRRRRRLRRRRR).symm.trans geometryR07LRLRRRRRLRRRRR) hit

theorem areaR07LRLRRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRRRLRRRR 8 hit with left | right
  · exact areaR07LRLRRRRRLRRRRL p w left
  · exact areaR07LRLRRRRRLRRRRR p w right

theorem areaR07LRLRRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRRRLRRR 7 hit with left | right
  · exact areaR07LRLRRRRRLRRRL p w left
  · exact areaR07LRLRRRRRLRRRR p w right

theorem areaR07LRLRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRRRLRR 1 hit with left | right
  · exact areaR07LRLRRRRRLRRL p w left
  · exact areaR07LRLRRRRRLRRR p w right

theorem areaR07LRLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRRRLR 7 hit with left | right
  · exact areaR07LRLRRRRRLRL p w left
  · exact areaR07LRLRRRRRLRR p w right

theorem areaR07LRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRRRL 2 hit with left | right
  · exact areaR07LRLRRRRRLL p w left
  · exact areaR07LRLRRRRRLR p w right

def boxR07LRLRRRRRR : Box := [(1179039625338073,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR07LRLRRRRRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRRRRRR : EfficientHigh.check ruleR07LRLRRRRRR boxR07LRLRRRRRR = true := by decide +kernel

theorem areaR07LRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRRRRRR boxR07LRLRRRRRR).symm.trans geometryR07LRLRRRRRR) hit

theorem areaR07LRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRRR 0 hit with left | right
  · exact areaR07LRLRRRRRL p w left
  · exact areaR07LRLRRRRRR p w right

theorem areaR07LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRRR 8 hit with left | right
  · exact areaR07LRLRRRRL p w left
  · exact areaR07LRLRRRRR p w right

theorem areaR07LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRRR 7 hit with left | right
  · exact areaR07LRLRRRL p w left
  · exact areaR07LRLRRRR p w right

theorem areaR07LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRR 2 hit with left | right
  · exact areaR07LRLRRL p w left
  · exact areaR07LRLRRR p w right

theorem areaR07LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLR 7 hit with left | right
  · exact areaR07LRLRL p w left
  · exact areaR07LRLRR p w right

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRL 6 hit with left | right
  · exact areaR07LRLL p w left
  · exact areaR07LRLR p w right

def boxR07LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (398,1794,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LRLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08LRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLL : EfficientHigh.check ruleR08LRLL boxR08LRLL = true := by decide +kernel

theorem areaR08LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLL boxR08LRLL).symm.trans geometryR08LRLL) hit

def boxR08LRLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LRLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,8610882487532388)]

def ruleR08LRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRL : EfficientHigh.check ruleR08LRLRL boxR08LRLRL = true := by decide +kernel

theorem areaR08LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRL boxR08LRLRL).symm.trans geometryR08LRLRL) hit

def boxR08LRLRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,8610882487532388)]

def boxR08LRLRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,217532810874874538),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,8610882487532388)]

def ruleR08LRLRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRL : EfficientHigh.check ruleR08LRLRRL boxR08LRLRRL = true := by decide +kernel

theorem areaR08LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRL boxR08LRLRRL).symm.trans geometryR08LRLRRL) hit

def boxR08LRLRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,8610882487532388)]

def boxR08LRLRRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,8610882487532388)]

def ruleR08LRLRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRL : EfficientHigh.check ruleR08LRLRRRL boxR08LRLRRRL = true := by decide +kernel

theorem areaR08LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRL boxR08LRLRRRL).symm.trans geometryR08LRLRRRL) hit

def boxR08LRLRRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,8610882487532388)]

def boxR08LRLRRRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR08LRLRRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRL : EfficientHigh.check ruleR08LRLRRRRL boxR08LRLRRRRL = true := by decide +kernel

theorem areaR08LRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRL boxR08LRLRRRRL).symm.trans geometryR08LRLRRRRL) hit

def boxR08LRLRRRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,218417090593878093),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR08LRLRRRRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRLL : EfficientHigh.check ruleR08LRLRRRRRLL boxR08LRLRRRRRLL = true := by decide +kernel

theorem areaR08LRLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLL boxR08LRLRRRRRLL).symm.trans geometryR08LRLRRRRRLL) hit

def boxR08LRLRRRRRLR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388)]

def ruleR08LRLRRRRRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRLRL : EfficientHigh.check ruleR08LRLRRRRRLRL boxR08LRLRRRRRLRL = true := by decide +kernel

theorem areaR08LRLRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRL boxR08LRLRRRRRLRL).symm.trans geometryR08LRLRRRRRLRL) hit

def boxR08LRLRRRRRLRR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLRRL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLRRLL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-679924198342820,-339962099171410),(4305441243766194,8610882487532388)]

def ruleR08LRLRRRRRLRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRLRRLL : EfficientHigh.check ruleR08LRLRRRRRLRRLL boxR08LRLRRRRRLRRLL = true := by decide +kernel

theorem areaR08LRLRRRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRRLL boxR08LRLRRRRRLRRLL).symm.trans geometryR08LRLRRRRRLRRLL) hit

def boxR08LRLRRRRRLRRLR : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLRRLRL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,6458161865649291)]

def ruleR08LRLRRRRRLRRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRLRRLRL : EfficientHigh.check ruleR08LRLRRRRRLRRLRL boxR08LRLRRRRRLRRLRL = true := by decide +kernel

theorem areaR08LRLRRRRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRRLRL boxR08LRLRRRRRLRRLRL).symm.trans geometryR08LRLRRRRRLRRLRL) hit

def boxR08LRLRRRRRLRRLRR : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-339962099171410,0),(6458161865649291,8610882487532388)]

def ruleR08LRLRRRRRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR08LRLRRRRRLRRLRR : EfficientHigh.check ruleR08LRLRRRRRLRRLRR boxR08LRLRRRRRLRRLRR = true := by decide +kernel

theorem areaR08LRLRRRRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRRLRR boxR08LRLRRRRRLRRLRR).symm.trans geometryR08LRLRRRRRLRRLRR) hit

theorem areaR08LRLRRRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRLRRLR 8 hit with left | right
  · exact areaR08LRLRRRRRLRRLRL p w left
  · exact areaR08LRLRRRRRLRRLRR p w right

theorem areaR08LRLRRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRLRRL 7 hit with left | right
  · exact areaR08LRLRRRRRLRRLL p w left
  · exact areaR08LRLRRRRRLRRLR p w right

def boxR08LRLRRRRRLRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLRRRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-679924198342820,-339962099171410),(4305441243766194,8610882487532388)]

def ruleR08LRLRRRRRLRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRLRRRL : EfficientHigh.check ruleR08LRLRRRRRLRRRL boxR08LRLRRRRRLRRRL = true := by decide +kernel

theorem areaR08LRLRRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRRRL boxR08LRLRRRRRLRRRL).symm.trans geometryR08LRLRRRRRLRRRL) hit

def boxR08LRLRRRRRLRRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,8610882487532388)]

def boxR08LRLRRRRRLRRRRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,6458161865649291)]

def ruleR08LRLRRRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRLRRRRL : EfficientHigh.check ruleR08LRLRRRRRLRRRRL boxR08LRLRRRRRLRRRRL = true := by decide +kernel

theorem areaR08LRLRRRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRRRRL boxR08LRLRRRRRLRRRRL).symm.trans geometryR08LRLRRRRRLRRRRL) hit

def boxR08LRLRRRRRLRRRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-339962099171410,0),(6458161865649291,8610882487532388)]

def ruleR08LRLRRRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 1, 9, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LRLRRRRRLRRRRR : EfficientHigh.check ruleR08LRLRRRRRLRRRRR boxR08LRLRRRRRLRRRRR = true := by decide +kernel

theorem areaR08LRLRRRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRLRRRRR boxR08LRLRRRRRLRRRRR).symm.trans geometryR08LRLRRRRRLRRRRR) hit

theorem areaR08LRLRRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRLRRRR 8 hit with left | right
  · exact areaR08LRLRRRRRLRRRRL p w left
  · exact areaR08LRLRRRRRLRRRRR p w right

theorem areaR08LRLRRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRLRRR 7 hit with left | right
  · exact areaR08LRLRRRRRLRRRL p w left
  · exact areaR08LRLRRRRRLRRRR p w right

theorem areaR08LRLRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRLRR 1 hit with left | right
  · exact areaR08LRLRRRRRLRRL p w left
  · exact areaR08LRLRRRRRLRRR p w right

theorem areaR08LRLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRLR 7 hit with left | right
  · exact areaR08LRLRRRRRLRL p w left
  · exact areaR08LRLRRRRRLRR p w right

theorem areaR08LRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRRL 2 hit with left | right
  · exact areaR08LRLRRRRRLL p w left
  · exact areaR08LRLRRRRRLR p w right

def boxR08LRLRRRRRR : Box := [(1179039625338073,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR08LRLRRRRRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLRRRRRR : EfficientHigh.check ruleR08LRLRRRRRR boxR08LRLRRRRRR = true := by decide +kernel

theorem areaR08LRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLRRRRRR boxR08LRLRRRRRR).symm.trans geometryR08LRLRRRRRR) hit

theorem areaR08LRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRRR 0 hit with left | right
  · exact areaR08LRLRRRRRL p w left
  · exact areaR08LRLRRRRRR p w right

theorem areaR08LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRRR 8 hit with left | right
  · exact areaR08LRLRRRRL p w left
  · exact areaR08LRLRRRRR p w right

theorem areaR08LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRRR 7 hit with left | right
  · exact areaR08LRLRRRL p w left
  · exact areaR08LRLRRRR p w right

theorem areaR08LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLRR 2 hit with left | right
  · exact areaR08LRLRRL p w left
  · exact areaR08LRLRRR p w right

theorem areaR08LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLR 7 hit with left | right
  · exact areaR08LRLRL p w left
  · exact areaR08LRLRR p w right

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRL 4 hit with left | right
  · exact areaR08LRLL p w left
  · exact areaR08LRLR p w right

def boxR08LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (398,1794,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4404965030923559,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4681336888824449,8610882487532388)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (398,1794,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLL : EfficientHigh.check ruleR10LRLL boxR10LRLL = true := by decide +kernel

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLL boxR10LRLL).symm.trans geometryR10LRLL) hit

def boxR10LRLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,8610882487532388)]

def ruleR10LRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRL : EfficientHigh.check ruleR10LRLRL boxR10LRLRL = true := by decide +kernel

theorem areaR10LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRL boxR10LRLRL).symm.trans geometryR10LRLRL) hit

def boxR10LRLRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,8610882487532388)]

def boxR10LRLRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,217532810874874538),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,8610882487532388)]

def ruleR10LRLRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRL : EfficientHigh.check ruleR10LRLRRL boxR10LRLRRL = true := by decide +kernel

theorem areaR10LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRL boxR10LRLRRL).symm.trans geometryR10LRLRRL) hit

def boxR10LRLRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,8610882487532388)]

def boxR10LRLRRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,8610882487532388)]

def ruleR10LRLRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRL : EfficientHigh.check ruleR10LRLRRRL boxR10LRLRRRL = true := by decide +kernel

theorem areaR10LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRL boxR10LRLRRRL).symm.trans geometryR10LRLRRRL) hit

def boxR10LRLRRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,8610882487532388)]

def boxR10LRLRRRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR10LRLRRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRL : EfficientHigh.check ruleR10LRLRRRRL boxR10LRLRRRRL = true := by decide +kernel

theorem areaR10LRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRL boxR10LRLRRRRL).symm.trans geometryR10LRLRRRRL) hit

def boxR10LRLRRRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,218417090593878093),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR10LRLRRRRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRLL : EfficientHigh.check ruleR10LRLRRRRRLL boxR10LRLRRRRRLL = true := by decide +kernel

theorem areaR10LRLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLL boxR10LRLRRRRRLL).symm.trans geometryR10LRLRRRRRLL) hit

def boxR10LRLRRRRRLR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388)]

def ruleR10LRLRRRRRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRLRL : EfficientHigh.check ruleR10LRLRRRRRLRL boxR10LRLRRRRRLRL = true := by decide +kernel

theorem areaR10LRLRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRL boxR10LRLRRRRRLRL).symm.trans geometryR10LRLRRRRRLRL) hit

def boxR10LRLRRRRRLRR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLRRL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLRRLL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,-339962099171410),(4305441243766194,8610882487532388)]

def ruleR10LRLRRRRRLRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRLRRLL : EfficientHigh.check ruleR10LRLRRRRRLRRLL boxR10LRLRRRRRLRRLL = true := by decide +kernel

theorem areaR10LRLRRRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRRLL boxR10LRLRRRRRLRRLL).symm.trans geometryR10LRLRRRRRLRRLL) hit

def boxR10LRLRRRRRLRRLR : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLRRLRL : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,6458161865649291)]

def ruleR10LRLRRRRRLRRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRLRRLRL : EfficientHigh.check ruleR10LRLRRRRRLRRLRL boxR10LRLRRRRRLRRLRL = true := by decide +kernel

theorem areaR10LRLRRRRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRRLRL boxR10LRLRRRRRLRRLRL).symm.trans geometryR10LRLRRRRRLRRLRL) hit

def boxR10LRLRRRRRLRRLRR : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-339962099171410,0),(6458161865649291,8610882487532388)]

def ruleR10LRLRRRRRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR10LRLRRRRRLRRLRR : EfficientHigh.check ruleR10LRLRRRRRLRRLRR boxR10LRLRRRRRLRRLRR = true := by decide +kernel

theorem areaR10LRLRRRRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRRLRR boxR10LRLRRRRRLRRLRR).symm.trans geometryR10LRLRRRRRLRRLRR) hit

theorem areaR10LRLRRRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRLRRLR 8 hit with left | right
  · exact areaR10LRLRRRRRLRRLRL p w left
  · exact areaR10LRLRRRRRLRRLRR p w right

theorem areaR10LRLRRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRLRRL 7 hit with left | right
  · exact areaR10LRLRRRRRLRRLL p w left
  · exact areaR10LRLRRRRRLRRLR p w right

def boxR10LRLRRRRRLRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLRRRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,-339962099171410),(4305441243766194,8610882487532388)]

def ruleR10LRLRRRRRLRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRLRRRL : EfficientHigh.check ruleR10LRLRRRRRLRRRL boxR10LRLRRRRRLRRRL = true := by decide +kernel

theorem areaR10LRLRRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRRRL boxR10LRLRRRRRLRRRL).symm.trans geometryR10LRLRRRRRLRRRL) hit

def boxR10LRLRRRRRLRRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,8610882487532388)]

def boxR10LRLRRRRRLRRRRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-339962099171410,0),(4305441243766194,6458161865649291)]

def ruleR10LRLRRRRRLRRRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRLRRRRL : EfficientHigh.check ruleR10LRLRRRRRLRRRRL boxR10LRLRRRRRLRRRRL = true := by decide +kernel

theorem areaR10LRLRRRRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRRRRL boxR10LRLRRRRRLRRRRL).symm.trans geometryR10LRLRRRRRLRRRRL) hit

def boxR10LRLRRRRRLRRRRR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(218417090593878093,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-339962099171410,0),(6458161865649291,8610882487532388)]

def ruleR10LRLRRRRRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR10LRLRRRRRLRRRRR : EfficientHigh.check ruleR10LRLRRRRRLRRRRR boxR10LRLRRRRRLRRRRR = true := by decide +kernel

theorem areaR10LRLRRRRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRLRRRRR boxR10LRLRRRRRLRRRRR).symm.trans geometryR10LRLRRRRRLRRRRR) hit

theorem areaR10LRLRRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRLRRRR 8 hit with left | right
  · exact areaR10LRLRRRRRLRRRRL p w left
  · exact areaR10LRLRRRRRLRRRRR p w right

theorem areaR10LRLRRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRLRRR 7 hit with left | right
  · exact areaR10LRLRRRRRLRRRL p w left
  · exact areaR10LRLRRRRRLRRRR p w right

theorem areaR10LRLRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRLRR 1 hit with left | right
  · exact areaR10LRLRRRRRLRRL p w left
  · exact areaR10LRLRRRRRLRRR p w right

theorem areaR10LRLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRLR 7 hit with left | right
  · exact areaR10LRLRRRRRLRL p w left
  · exact areaR10LRLRRRRRLRR p w right

theorem areaR10LRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRRL 2 hit with left | right
  · exact areaR10LRLRRRRRLL p w left
  · exact areaR10LRLRRRRRLR p w right

def boxR10LRLRRRRRR : Box := [(1179039625338073,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR10LRLRRRRRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLRRRRRR : EfficientHigh.check ruleR10LRLRRRRRR boxR10LRLRRRRRR = true := by decide +kernel

theorem areaR10LRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRRRRR boxR10LRLRRRRRR).symm.trans geometryR10LRLRRRRRR) hit

theorem areaR10LRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRRR 0 hit with left | right
  · exact areaR10LRLRRRRRL p w left
  · exact areaR10LRLRRRRRR p w right

theorem areaR10LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRRR 8 hit with left | right
  · exact areaR10LRLRRRRL p w left
  · exact areaR10LRLRRRRR p w right

theorem areaR10LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRR 7 hit with left | right
  · exact areaR10LRLRRRL p w left
  · exact areaR10LRLRRRR p w right

theorem areaR10LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRR 2 hit with left | right
  · exact areaR10LRLRRL p w left
  · exact areaR10LRLRRR p w right

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLR 7 hit with left | right
  · exact areaR10LRLRL p w left
  · exact areaR10LRLRR p w right

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 4 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 0 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (398,1794,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4391491701990347,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4688044009677499,8610882487532388)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (398,1794,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(2485497723244996,8610882487532388),(-5439393586742557,0),(1369869626432478,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(2485497723244996,8610882487532388),(-5439393586742557,0),(1369869626432478,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 12, 1, 4, 7]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(2485497723244996,8610882487532388),(-5439393586742557,0),(1369869626432478,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (398,1794,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def boxR13LRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def boxR13LRLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,4640122827338515)]

def ruleR13LRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLL : EfficientHigh.check ruleR13LRLL boxR13LRLL = true := by decide +kernel

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLL boxR13LRLL).symm.trans geometryR13LRLL) hit

def boxR13LRLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(4640122827338515,8610882487532388)]

def boxR13LRLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,-2719696793371279),(4640122827338515,8610882487532388)]

def ruleR13LRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLRL : EfficientHigh.check ruleR13LRLRL boxR13LRLRL = true := by decide +kernel

theorem areaR13LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRL boxR13LRLRL).symm.trans geometryR13LRLRL) hit

def boxR13LRLRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-2719696793371279,0),(4640122827338515,8610882487532388)]

def boxR13LRLRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,217532810874874538),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-2719696793371279,0),(4640122827338515,8610882487532388)]

def ruleR13LRLRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLRRL : EfficientHigh.check ruleR13LRLRRL boxR13LRLRRL = true := by decide +kernel

theorem areaR13LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRRL boxR13LRLRRL).symm.trans geometryR13LRLRRL) hit

def boxR13LRLRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-2719696793371279,0),(4640122827338515,8610882487532388)]

def ruleR13LRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 10, 11, 2]⟩,.terminal⟩] .done

theorem geometryR13LRLRRR : EfficientHigh.check ruleR13LRLRRR boxR13LRLRRR = true := by decide +kernel

theorem areaR13LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRRR boxR13LRLRRR).symm.trans geometryR13LRLRRR) hit

theorem areaR13LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLRR 2 hit with left | right
  · exact areaR13LRLRRL p w left
  · exact areaR13LRLRRR p w right

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLR 7 hit with left | right
  · exact areaR13LRLRL p w left
  · exact areaR13LRLRR p w right

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 8 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(1846872884565052,8610882487532388),(-5439393586742557,0),(669363167144643,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (398,1794,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def boxR14LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def boxR14LRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def boxR14LRLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(977894329264660,8610882487532388)]

def boxR14LRLLL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(977894329264660,8610882487532388)]

def ruleR14LRLLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLLL : EfficientHigh.check ruleR14LRLLL boxR14LRLLL = true := by decide +kernel

theorem areaR14LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLL boxR14LRLLL).symm.trans geometryR14LRLLL) hit

def boxR14LRLLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(977894329264660,8610882487532388)]

def boxR14LRLLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,217532810874874538),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(977894329264660,8610882487532388)]

def ruleR14LRLLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLLRL : EfficientHigh.check ruleR14LRLLRL boxR14LRLLRL = true := by decide +kernel

theorem areaR14LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRL boxR14LRLLRL).symm.trans geometryR14LRLLRL) hit

def boxR14LRLLRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(977894329264660,8610882487532388)]

def boxR14LRLLRRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(977894329264660,8610882487532388)]

def boxR14LRLLRRLL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(977894329264660,4794388408398524)]

def ruleR14LRLLRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLLRRLL : EfficientHigh.check ruleR14LRLLRRLL boxR14LRLLRRLL = true := by decide +kernel

theorem areaR14LRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRLL boxR14LRLLRRLL).symm.trans geometryR14LRLLRRLL) hit

def boxR14LRLLRRLR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4794388408398524,8610882487532388)]

def ruleR14LRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 10, 11, 2]⟩,.terminal⟩] .done

theorem geometryR14LRLLRRLR : EfficientHigh.check ruleR14LRLLRRLR boxR14LRLLRRLR = true := by decide +kernel

theorem areaR14LRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRLR boxR14LRLLRRLR).symm.trans geometryR14LRLLRRLR) hit

theorem areaR14LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLRRL 8 hit with left | right
  · exact areaR14LRLLRRLL p w left
  · exact areaR14LRLLRRLR p w right

def boxR14LRLLRRR : Box := [(1179039625338073,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(977894329264660,8610882487532388)]

def ruleR14LRLLRRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLLRRR : EfficientHigh.check ruleR14LRLLRRR boxR14LRLLRRR = true := by decide +kernel

theorem areaR14LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRR boxR14LRLLRRR).symm.trans geometryR14LRLLRRR) hit

theorem areaR14LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLRR 0 hit with left | right
  · exact areaR14LRLLRRL p w left
  · exact areaR14LRLLRRR p w right

theorem areaR14LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLR 2 hit with left | right
  · exact areaR14LRLLRL p w left
  · exact areaR14LRLLRR p w right

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLL 7 hit with left | right
  · exact areaR14LRLLL p w left
  · exact areaR14LRLLR p w right

def boxR14LRLR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def boxR14LRLRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(977894329264660,8610882487532388)]

def ruleR14LRLRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRL : EfficientHigh.check ruleR14LRLRL boxR14LRLRL = true := by decide +kernel

theorem areaR14LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRL boxR14LRLRL).symm.trans geometryR14LRLRL) hit

def boxR14LRLRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(977894329264660,8610882487532388)]

def boxR14LRLRRL : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(215764251436867428,217532810874874538),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(977894329264660,8610882487532388)]

def ruleR14LRLRRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRRL : EfficientHigh.check ruleR14LRLRRL boxR14LRLRRL = true := by decide +kernel

theorem areaR14LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRL boxR14LRLRRL).symm.trans geometryR14LRLRRL) hit

def boxR14LRLRRR : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(977894329264660,8610882487532388)]

def boxR14LRLRRRL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(977894329264660,8610882487532388)]

def boxR14LRLRRRLL : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(977894329264660,4794388408398524)]

def ruleR14LRLRRRLL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRRRLL : EfficientHigh.check ruleR14LRLRRRLL boxR14LRLRRRLL = true := by decide +kernel

theorem areaR14LRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRRLL boxR14LRLRRRLL).symm.trans geometryR14LRLRRRLL) hit

def boxR14LRLRRRLR : Box := [(0,1179039625338073),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4794388408398524,8610882487532388)]

def ruleR14LRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 10, 11, 2]⟩,.terminal⟩] .done

theorem geometryR14LRLRRRLR : EfficientHigh.check ruleR14LRLRRRLR boxR14LRLRRRLR = true := by decide +kernel

theorem areaR14LRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRRLR boxR14LRLRRRLR).symm.trans geometryR14LRLRRRLR) hit

theorem areaR14LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRRRL 8 hit with left | right
  · exact areaR14LRLRRRLL p w left
  · exact areaR14LRLRRRLR p w right

def boxR14LRLRRRR : Box := [(1179039625338073,2358079250676146),(113187804032455044,127336279536511924),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(977894329264660,8610882487532388)]

def ruleR14LRLRRRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRRRR : EfficientHigh.check ruleR14LRLRRRR boxR14LRLRRRR = true := by decide +kernel

theorem areaR14LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRRR boxR14LRLRRRR).symm.trans geometryR14LRLRRRR) hit

theorem areaR14LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRRR 0 hit with left | right
  · exact areaR14LRLRRRL p w left
  · exact areaR14LRLRRRR p w right

theorem areaR14LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRR 2 hit with left | right
  · exact areaR14LRLRRL p w left
  · exact areaR14LRLRRR p w right

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLR 7 hit with left | right
  · exact areaR14LRLRL p w left
  · exact areaR14LRLRR p w right

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 6 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 0 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(977894329264660,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (398,1794,8,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,14726535153169018),(-21757574346970227,-16318180760227671),(8610882487532388,17177654198298519),(-5439393586742557,0),(5137113420905329,8610882487532388)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 10, 11, 2]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (398,1794,9,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0398B000
