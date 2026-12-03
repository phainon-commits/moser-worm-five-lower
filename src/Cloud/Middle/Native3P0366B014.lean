import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨59103533337681408,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6618577303480576,[7, 12, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2506901053376512,[4, 7, 12, 0, 8, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2227246512344576,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1601335831044864,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (366,1873,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,1873,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨59103533337681408,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6618577303480576,[7, 12, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2506901053376512,[4, 7, 12, 0, 8, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2227246512344576,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1601335831044864,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨59103533337681408,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6618577303480576,[7, 12, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2506901053376512,[4, 7, 12, 0, 8, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2227246512344576,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1601335831044864,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,1873,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨59103533337681408,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6618577303480576,[7, 12, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2506901053376512,[4, 7, 12, 0, 8, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2227246512344576,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1601335831044864,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨59103533337681408,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6618577303480576,[7, 12, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2506901053376512,[4, 7, 12, 0, 8, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2227246512344576,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1601335831044864,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (366,1873,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,1873,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨59103533337681408,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6618577303480576,[7, 12, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2506901053376512,[4, 7, 12, 0, 8, 3, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2227246512344576,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1601335831044864,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,1873,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(0,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(0,2719696793371278),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(0,2719696793371278),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR02LLL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(0,2719696793371278),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(0,2719696793371278),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(0,2719696793371278),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨25338745209367040,[4, 0, 9, 5, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2160343218284800,[12, 9, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24361290256972800,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20197215353303296,[10, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨25338745209367040,[4, 0, 9, 5, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2160343218284800,[12, 9, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24361290256972800,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20197215353303296,[10, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,2027,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(0,2719696793371278),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def boxR03L : Box := [(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(0,1359848396685639),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def boxR03RL : Box := [(7074237752028440,8253277377366513),(123799160660497704,125567720098504814),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 6, 4, 7, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def boxR03RRL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-1359848396685640,-679924198342820),(1614540466412322,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-679924198342820,0),(1614540466412322,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,2075,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def boxR04L : Box := [(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def boxR04LL : Box := [(7074237752028440,8253277377366513),(123799160660497704,125567720098504814),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 6, 4, 7, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def boxR04LRL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(-1359848396685640,-679924198342820),(1614540466412322,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(-679924198342820,0),(1614540466412322,2152720621883097)]

theorem exactR04LRR : native3View.lookup (366,2075,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2075,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(7074237752028440,8253277377366513),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(4079545190056917,5439393586742556),(8072702332061613,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(-1359848396685640,0),(1614540466412322,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,2075,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨43874682265318912,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16873866266998784,[5, 1, 11, 6, 4, 7, 12, 0, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8598601869900800,[8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2710443635709440,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨43874682265318912,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16873866266998784,[5, 1, 11, 6, 4, 7, 12, 0, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8598601869900800,[8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2710443635709440,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,2153,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨43874682265318912,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16873866266998784,[5, 1, 11, 6, 4, 7, 12, 0, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8598601869900800,[8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2710443635709440,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,2153,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨36500946841394176,[7, 0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20318284343732480,[4, 7, 0, 9, 2, 5, 3, 10, 1, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8421718835316480,[3, 1, 11, 6, 4, 7, 12, 0, 8]⟩,.terminal⟩,⟨⟨6816644017484800,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done) .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (366,2222,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2222,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨36500946841394176,[7, 0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20318284343732480,[4, 7, 0, 9, 2, 5, 3, 10, 1, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8421718835316480,[3, 1, 11, 6, 4, 7, 12, 0, 8]⟩,.terminal⟩,⟨⟨6816644017484800,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨36500946841394176,[7, 0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20318284343732480,[4, 7, 0, 9, 2, 5, 3, 10, 1, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8421718835316480,[3, 1, 11, 6, 4, 7, 12, 0, 8]⟩,.terminal⟩,⟨⟨6816644017484800,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,2222,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(0,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (366,2227,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2227,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (366,2227,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2227,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (366,2227,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2227,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨60568380485253120,[7, 0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11489213552674816,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,2227,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LLL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (366,2227,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2227,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (366,2227,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2227,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (366,2227,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2227,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨60568380485253120,[7, 0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11489213552674816,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,2227,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LLL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (366,2250,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2250,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (366,2250,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2250,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨9524688754280192,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18711421502844160,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨12301527614140416,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13578457668649728,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1814257967743744,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16127240530269696,[7, 0, 9, 2, 5, 3, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨9524688754280192,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18711421502844160,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨12301527614140416,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13578457668649728,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1814257967743744,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16127240530269696,[7, 0, 9, 2, 5, 3, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,2250,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨27150543399896064,[7, 0, 9, 2, 5, 3, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨144586523463936,[4, 0, 2, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11707919841946624,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33054544272621312,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (366,2263,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2263,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨27150543399896064,[7, 0, 9, 2, 5, 3, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨144586523463936,[4, 0, 2, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11707919841946624,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33054544272621312,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨27150543399896064,[7, 0, 9, 2, 5, 3, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨144586523463936,[4, 0, 2, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11707919841946624,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33054544272621312,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,2263,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨38074241003665152,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1131748457493248,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32851604576769536,[6, 4, 7, 0, 9, 2, 5, 3, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

def boxR12LRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (366,2267,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2267,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨38074241003665152,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1131748457493248,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32851604576769536,[6, 4, 7, 0, 9, 2, 5, 3, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨38074241003665152,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1131748457493248,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32851604576769536,[6, 4, 7, 0, 9, 2, 5, 3, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,2267,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 12, 0, 9, 8, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 7, 12, 0, 9, 8, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,2275,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR14RLL : native3View.lookup (366,2317,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR14RLR : native3View.lookup (366,2317,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR14RRL : native3View.lookup (366,2317,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR14RRR : native3View.lookup (366,2317,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,2317,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR15RLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR15RLL : native3View.lookup (366,2317,4,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,4,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR15RLR : native3View.lookup (366,2317,5,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,5,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR15RRL : native3View.lookup (366,2317,6,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,6,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR15RRR : native3View.lookup (366,2317,7,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,2317,7,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,2317,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B014
