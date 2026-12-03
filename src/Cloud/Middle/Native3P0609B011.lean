import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0609B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done))

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (609,1219,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1219,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (609,1219,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (609,1220,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1220,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (609,1220,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1220,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (609,1220,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨60611322129620736,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11446271908307200,[12, 0, 9, 6, 2, 1, 3, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (609,1227,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1227,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (609,1227,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1227,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (609,1227,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨33244992989817344,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741753797256704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2179676086704896,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13804431120086784,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7006511988733696,[3, 5, 12, 0, 9, 6, 2, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6097265682327040,[12, 0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8982962373001472,[12, 0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨33244992989817344,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741753797256704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2179676086704896,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13804431120086784,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7006511988733696,[3, 5, 12, 0, 9, 6, 2, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6097265682327040,[12, 0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8982962373001472,[12, 0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (609,1231,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1231,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨33244992989817344,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨741753797256704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2179676086704896,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13804431120086784,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7006511988733696,[3, 5, 12, 0, 9, 6, 2, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6097265682327040,[12, 0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8982962373001472,[12, 0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (609,1231,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨13788084270765056,[12, 0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨751795084634624,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨2161601755816448,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2502196394196480,[2, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5093260645938432,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17673192945358848,[12, 0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7800551849861888,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨22286911091356160,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (609,1233,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1233,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (609,1233,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1233,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (609,1233,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨1155075808795648,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨3038963454227456,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2399720037036288,[9, 2, 7, 1, 3, 5, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29113848753358592,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36349985984509952,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨1155075808795648,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨3038963454227456,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2399720037036288,[9, 2, 7, 1, 3, 5, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29113848753358592,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36349985984509952,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)) .done)))

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (609,1238,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1238,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨1155075808795648,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨3038963454227456,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2399720037036288,[9, 2, 7, 1, 3, 5, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29113848753358592,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36349985984509952,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (609,1238,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨3979009711872256,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨56213521024110592,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11841449663154944,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23613638790144,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨3979009711872256,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨56213521024110592,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11841449663154944,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23613638790144,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))))

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (609,1242,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1242,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨3979009711872256,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨56213521024110592,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11841449663154944,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23613638790144,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (609,1242,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,14148475504056880),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (609,1245,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1245,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (609,1245,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨45413877903178496,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12891598932586496,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7113756141648896,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6638361060514048,[5, 12, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨45413877903178496,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12891598932586496,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7113756141648896,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6638361060514048,[5, 12, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (609,1250,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1250,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨45413877903178496,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12891598932586496,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7113756141648896,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6638361060514048,[5, 12, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (609,1250,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,14148475504056880),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨21261142457406720,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15788370488703744,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3870150176431104,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17447106754138368,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2484225815640576,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨11206598345607424,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (609,1251,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1251,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨21261142457406720,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15788370488703744,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3870150176431104,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17447106754138368,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2484225815640576,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨11206598345607424,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (609,1251,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (609,1268,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1268,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RRR : native3View.lookup (609,1268,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1268,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (609,1268,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11RLL : native3View.lookup (609,1269,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1269,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨14018383920748288,[1, 4, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨28183972851132160,[5, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2451344365073152,[2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨27403892900974336,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (609,1269,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (609,1274,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1274,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (609,1274,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (609,1276,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1276,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (609,1276,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1276,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (609,1276,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨1252101045997056,[5, 0, 9, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27827846104644352,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42505575978587904,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨472070908698624,[7, 1, 11, 5, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done) .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (609,1277,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1277,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨1252101045997056,[5, 0, 9, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27827846104644352,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42505575978587904,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨472070908698624,[7, 1, 11, 5, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (609,1277,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨36762133107504128,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨28391285736655104,[2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6453154831880960,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨451020361887744,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (609,1278,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1278,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨36762133107504128,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨28391285736655104,[2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6453154831880960,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨451020361887744,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (609,1278,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0609B011
