import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0398B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 0, 5, 12, 1, 6, 4, 10]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 0, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (398,782,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR01L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 0, 5, 12, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (398,783,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR02L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 0, 5, 12, 1, 6, 4, 10]⟩,(.cut 1 6 true (.side 0 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 0, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (398,783,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR03L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR03LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 5, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR03LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 7, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

theorem exactR03LRR : native3View.lookup (398,809,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,809,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR03RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR03RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 7, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7, 11]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR03RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 7, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 8, 1, 9, 6, 4, 7, 11]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (398,809,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR04L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 5, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR04RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def boxR04RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,1) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 8, 5, 1, 9, 6, 4, 10, 11]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (398,809,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨31275563476539904,[4, 10, 11, 0, 2, 3, 12, 1]⟩,.terminal⟩,⟨⟨27084603518156288,[10, 11, 0, 2, 12, 1, 9, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5940573312229888,[1, 4, 10, 11, 0, 8]⟩,.terminal⟩,⟨⟨5571044627058432,[4, 10, 11, 2, 5, 1]⟩,.terminal⟩,⟨⟨955787834217984,[1, 4, 7, 11, 0, 8]⟩,.terminal⟩,⟨⟨1230021269725440,[4, 10, 11, 0, 2, 5, 12, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 1, 4, 10]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (398,834,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 5, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 1, 9, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (398,848,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR07LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR07LLR : native3View.lookup (398,848,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,848,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR07LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR07LRR : native3View.lookup (398,848,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,848,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 3, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (398,848,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR08LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR08LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR08LRL : native3View.lookup (398,848,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,848,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR08LRR : native3View.lookup (398,848,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,848,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 3, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (398,848,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR09LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR09LLR : native3View.lookup (398,848,6,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,848,6,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 3, 1, 9, 6, 4, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (398,848,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (398,848,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR11L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 12, 1, 6, 4, 7, 10]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (398,914,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR12L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR12LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR12LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR12LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 12, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR12RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR12RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR12RRL : native3View.lookup (398,937,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,937,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR12RRR : native3View.lookup (398,937,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,937,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (398,937,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR13RLL : native3View.lookup (398,937,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,937,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR13RLR : native3View.lookup (398,937,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,937,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 12, 1, 6, 4, 10]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (398,937,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR14RLL : native3View.lookup (398,941,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,941,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR14RLR : native3View.lookup (398,941,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,941,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 12, 1, 6, 4, 10]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (398,941,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR15LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR15LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR15LLR : native3View.lookup (398,965,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,965,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def boxR15LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

theorem exactR15LRR : native3View.lookup (398,965,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,965,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 1, 9, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (398,965,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0398B003
