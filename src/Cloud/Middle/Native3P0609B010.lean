import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0609B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨20585603222848256,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨28141612651955712,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨3859231376452608,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7486749993523712,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10405701332840448,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1578695460307200,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨20585603222848256,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨28141612651955712,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨3859231376452608,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7486749993523712,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10405701332840448,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1578695460307200,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done))

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (609,1176,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1176,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨20585603222848256,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨28141612651955712,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨3859231376452608,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7486749993523712,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10405701332840448,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1578695460307200,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (609,1176,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (609,1178,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1178,0,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (609,1178,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (609,1179,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1179,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (609,1179,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR03RLR : native3View.lookup (609,1181,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1181,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (609,1181,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (609,1183,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1183,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (609,1183,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1183,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (609,1183,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (609,1187,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨69304425830479360,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1238911234337536,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1514256973111040,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (609,1188,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1188,0,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨69304425830479360,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1238911234337536,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1514256973111040,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (609,1188,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨69304425830479360,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1238911234337536,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1514256973111040,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07LRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (609,1188,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1188,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (609,1188,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1188,2,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨69304425830479360,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1238911234337536,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1514256973111040,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) .done .done)))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (609,1188,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨26377114235458816,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23885063546252288,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨441499284677120,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19586783688687616,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1767133282852096,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨26377114235458816,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23885063546252288,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨441499284677120,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19586783688687616,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1767133282852096,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (609,1191,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1191,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR08RRR : native3View.lookup (609,1191,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1191,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (609,1191,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨11353655605463552,[1, 5, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32300942450195456,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3477703077179648,[2, 7, 1, 4, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21753934193942784,[12, 0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3171358711146496,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨11353655605463552,[1, 5, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32300942450195456,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3477703077179648,[2, 7, 1, 4, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21753934193942784,[12, 0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3171358711146496,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (609,1192,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (609,1193,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1193,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10RRL : native3View.lookup (609,1193,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1193,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (609,1193,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1193,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (609,1193,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (609,1198,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1198,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (609,1198,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1198,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (609,1198,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1198,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (609,1198,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12LRL : native3View.lookup (609,1200,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1200,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (609,1200,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1200,1,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (609,1200,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1200,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (609,1200,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1200,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (609,1200,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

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

def boxR13R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (609,1204,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1204,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (609,1204,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1204,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (609,1204,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨26209191384716800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20033936495468800,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23398871841391360,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨592349108965376,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1823245207385600,[12, 0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (609,1213,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1213,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done) .done) .done))

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨26209191384716800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20033936495468800,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23398871841391360,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨592349108965376,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1823245207385600,[12, 0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (609,1213,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1213,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (609,1213,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1213,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (609,1213,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (609,1217,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1217,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (609,1217,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1217,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (609,1217,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1217,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (609,1217,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0609B010
