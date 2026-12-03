import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0609B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(332931314204838469,333152384134589358),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit

def boxR00LRR : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LRRL : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := by decide +kernel

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit

def boxR00LRRR : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def boxR00LRRRL : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5099431487571146,5269412537156851),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR00LRRRL : EfficientHigh.check ruleR00LRRRL boxR00LRRRL = true := by decide +kernel

theorem areaR00LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRL boxR00LRRRL).symm.trans geometryR00LRRRL) hit

def boxR00LRRRR : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5269412537156851,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def boxR00LRRRRL : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def boxR00LRRRRLL : Box := [(61310060517579817,62489100142917890),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00LRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRRRLL : EfficientHigh.check ruleR00LRRRRLL boxR00LRRRRLL = true := by decide +kernel

theorem areaR00LRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRRLL boxR00LRRRRLL).symm.trans geometryR00LRRRRLL) hit

def boxR00LRRRRLR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5269412537156851,5354403061949703),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00LRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRRRLR : EfficientHigh.check ruleR00LRRRRLR boxR00LRRRRLR = true := by decide +kernel

theorem areaR00LRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRRLR boxR00LRRRRLR).symm.trans geometryR00LRRRRLR) hit

theorem areaR00LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRRL 0 hit with left | right
  · exact areaR00LRRRRLL p w left
  · exact areaR00LRRRRLR p w right

def boxR00LRRRRR : Box := [(61310060517579817,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5354403061949703,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def boxR00LRRRRRL : Box := [(61310060517579817,62489100142917890),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5354403061949703,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00LRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRRRRL : EfficientHigh.check ruleR00LRRRRRL boxR00LRRRRRL = true := by decide +kernel

theorem areaR00LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRRRL boxR00LRRRRRL).symm.trans geometryR00LRRRRRL) hit

def boxR00LRRRRRR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5354403061949703,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRRRRR : EfficientHigh.check ruleR00LRRRRRR boxR00LRRRRRR = true := by decide +kernel

theorem areaR00LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRRRR boxR00LRRRRRR).symm.trans geometryR00LRRRRRR) hit

theorem areaR00LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRRR 0 hit with left | right
  · exact areaR00LRRRRRL p w left
  · exact areaR00LRRRRRR p w right

theorem areaR00LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRR 3 hit with left | right
  · exact areaR00LRRRRL p w left
  · exact areaR00LRRRRR p w right

theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRR 3 hit with left | right
  · exact areaR00LRRRL p w left
  · exact areaR00LRRRR p w right

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 7 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4439986282633889,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4609429174582120),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (609,1198,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4747601772877667),(-1359848396685640,0),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4574531321501583,-4439986282633889),(0,1359848396685639),(-5381801554707744,-4747601772877667),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4439986282633889,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4747601772877667),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (609,1198,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,679924198342819),(-5381801554707744,-5112711476972357),(-339962099171410,0),(-1076360310941549,0)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(-339962099171410,0),(-1076360310941549,0)]

def boxR02LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-339962099171410,0),(-1076360310941549,0)]

def boxR02LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-339962099171410,-169981049585705),(-1076360310941549,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨59991961382554368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6503951842057472,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5561680813316096,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-169981049585705,0),(-1076360310941549,0)]

def boxR02LLRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-169981049585705,0),(-1076360310941549,-538180155470775)]

def ruleR02LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LLRL : EfficientHigh.check ruleR02LLRL boxR02LLRL = true := by decide +kernel

theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRL boxR02LLRL).symm.trans geometryR02LLRL) hit

def boxR02LLRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-169981049585705,0),(-538180155470775,0)]

def ruleR02LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LLRR : EfficientHigh.check ruleR02LLRR boxR02LLRR = true := by decide +kernel

theorem areaR02LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRR boxR02LLRR).symm.trans geometryR02LLRR) hit

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLR 8 hit with left | right
  · exact areaR02LLRL p w left
  · exact areaR02LLRR p w right

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5247256515840051,-5112711476972357),(-339962099171410,0),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨59991961382554368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6503951842057472,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5561680813316096,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4574531321501583,-4305441243766195),(339962099171409,679924198342819),(-5381801554707744,-5112711476972357),(-339962099171410,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨59991961382554368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6503951842057472,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5561680813316096,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (609,1313,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,64257659580925000),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR03L : Box := [(63668139768255964,64257659580925000),(336026293221350912,336468433080852689),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨1294623500937216,[5, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩,⟨⟨11380809726296832,[5, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨22234354731055360,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨37147806079638528,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(63668139768255964,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR03RL : Box := [(63668139768255964,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR03RLL : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR03RLLL : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,6189958033024885),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR03RLLLL : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,6189958033024885),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-5314529035273898),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR03RLLLLL : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,6189958033024885),(4759469388399736,5099431487571146),(-4843621399236970,-4574531321501583),(0,339962099171409),(-5381801554707744,-5314529035273898),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03RLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RLLLLL : EfficientHigh.check ruleR03RLLLLL boxR03RLLLLL = true := by decide +kernel

theorem areaR03RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLLLL boxR03RLLLLL).symm.trans geometryR03RLLLLL) hit

def boxR03RLLLLR : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,6189958033024885),(4759469388399736,5099431487571146),(-4574531321501583,-4305441243766195),(0,339962099171409),(-5381801554707744,-5314529035273898),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03RLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLLLLR : EfficientHigh.check ruleR03RLLLLR boxR03RLLLLR = true := by decide +kernel

theorem areaR03RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLLLR boxR03RLLLLR).symm.trans geometryR03RLLLLR) hit

theorem areaR03RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLLLL 4 hit with left | right
  · exact areaR03RLLLLL p w left
  · exact areaR03RLLLLR p w right

def boxR03RLLLR : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(5305678314021330,6189958033024885),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5314529035273898,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03RLLLR : FullHigh.Rule := .corner [⟨⟨30714464631066112,[11, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨33183429296986624,[5, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨8159700109875200,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03RLLLR : EfficientHigh.check ruleR03RLLLR boxR03RLLLR = true := by decide +kernel

theorem areaR03RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLLR boxR03RLLLR).symm.trans geometryR03RLLLR) hit

theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLLL 6 hit with left | right
  · exact areaR03RLLLL p w left
  · exact areaR03RLLLR p w right

def boxR03RLLR : Box := [(63668139768255964,63962899674590482),(336468433080852689,336910572940354467),(6189958033024885,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLLR : EfficientHigh.check ruleR03RLLR boxR03RLLR = true := by decide +kernel

theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLR boxR03RLLR).symm.trans geometryR03RLLR) hit

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 2 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right

def boxR03RLR : Box := [(63962899674590482,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨1294623500937216,[5, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩,⟨⟨11380809726296832,[5, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨22234354731055360,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨37147806079638528,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,64257659580925000),(336468433080852689,336910572940354467),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(339962099171409,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨1294623500937216,[5, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩,⟨⟨11380809726296832,[5, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨22234354731055360,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨37147806079638528,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (609,1375,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,64257659580925000),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(63668139768255964,64257659580925000),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4574531321501583),(0,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨46047271182905344,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2714805556932352,[5, 0, 9, 2, 10, 1, 3]⟩,.terminal⟩,⟨⟨23295517298090240,[5, 0, 9, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(63668139768255964,64257659580925000),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4574531321501583,-4305441243766195),(0,679924198342819),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (609,1377,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,64257659580925000),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5112711476972357),(-679924198342820,0),(-1076360310941549,0)]

def boxR05L : Box := [(63668139768255964,64257659580925000),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def boxR05LL : Box := [(63668139768255964,64257659580925000),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(63668139768255964,64257659580925000),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def boxR05LRL : Box := [(63668139768255964,63962899674590482),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def boxR05LRLL : Box := [(63668139768255964,63962899674590482),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,-538180155470775)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(63668139768255964,63962899674590482),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-538180155470775,0)]

def ruleR05LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LRLR : EfficientHigh.check ruleR05LRLR boxR05LRLR = true := by decide +kernel

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLR boxR05LRLR).symm.trans geometryR05LRLR) hit

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 8 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(63962899674590482,64257659580925000),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5381801554707744,-5247256515840051),(-679924198342820,0),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨2561198468161280,[11, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨69496395569766656,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,64257659580925000),(337352712799856244,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,849905247928524),(-5247256515840051,-5112711476972357),(-679924198342820,0),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : tailAdaptiveView.lookup (609,1383,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRLLL : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRLLLL : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRLLLL : EfficientHigh.check ruleR06LRLLLL boxR06LRLLLL = true := by decide +kernel

theorem areaR06LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLLL boxR06LRLLLL).symm.trans geometryR06LRLLLL) hit

def boxR06LRLLLR : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRLLLRL : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06LRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRLLLRL : EfficientHigh.check ruleR06LRLLLRL boxR06LRLLLRL = true := by decide +kernel

theorem areaR06LRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLLRL boxR06LRLLLRL).symm.trans geometryR06LRLLLRL) hit

def boxR06LRLLLRR : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06LRLLLRRL : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LRLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06LRLLLRRL : EfficientHigh.check ruleR06LRLLLRRL boxR06LRLLLRRL = true := by decide +kernel

theorem areaR06LRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLLRRL boxR06LRLLLRRL).symm.trans geometryR06LRLLLRRL) hit

def boxR06LRLLLRRR : Box := [(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LRLLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LRLLLRRR : EfficientHigh.check ruleR06LRLLLRRR boxR06LRLLLRRR = true := by decide +kernel

theorem areaR06LRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLLRRR boxR06LRLLLRRR).symm.trans geometryR06LRLLLRRR) hit

theorem areaR06LRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLLLRR 5 hit with left | right
  · exact areaR06LRLLLRRL p w left
  · exact areaR06LRLLLRRR p w right

theorem areaR06LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLLLR 7 hit with left | right
  · exact areaR06LRLLLRL p w left
  · exact areaR06LRLLLRR p w right

theorem areaR06LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLLL 2 hit with left | right
  · exact areaR06LRLLLL p w left
  · exact areaR06LRLLLR p w right

def boxR06LRLLR : Box := [(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LRLLR : EfficientHigh.check ruleR06LRLLR boxR06LRLLR = true := by decide +kernel

theorem areaR06LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLR boxR06LRLLR).symm.trans geometryR06LRLLR) hit

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLL 0 hit with left | right
  · exact areaR06LRLLL p w left
  · exact areaR06LRLLR p w right

def boxR06LRLR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRLRL : Box := [(61310060517579817,61899580330248853),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRLRL : EfficientHigh.check ruleR06LRLRL boxR06LRLRL = true := by decide +kernel

theorem areaR06LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRL boxR06LRLRL).symm.trans geometryR06LRLRL) hit

def boxR06LRLRR : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2959990855089260),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LRLRR : EfficientHigh.check ruleR06LRLRR boxR06LRLRR = true := by decide +kernel

theorem areaR06LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRR boxR06LRLRR).symm.trans geometryR06LRLRR) hit

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLR 0 hit with left | right
  · exact areaR06LRLRL p w left
  · exact areaR06LRLRR p w right

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 1 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-2959990855089260,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,3059658892542687),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : tailAdaptiveView.lookup (609,1750,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,4736994174459345),(-8465164738565129,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (609,1821,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2734829248407213),(-10878787173485114,-5439393586742557),(-4417912339420294,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨7855220350735616,[4, 0, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26684622743018240,[1, 3, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2412622989594112,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨35105127954579968,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (609,1865,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,69563337894946331),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-7378807157026758),(-2719696793371279,0),(-1641134762643901,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (609,1894,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(1186946379935616,2719696793371278),(-8092322173766262,-7117337530148852),(-2719696793371279,0),(-1575494617930991,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (609,1899,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(497719816418477,2719696793371278),(-8238869305640898,-6815201479499701),(-2719696793371279,0),(-1640421392462926,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (609,1899,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(16911196744761,2719696793371278),(-8160197545046228,-6445525845958800),(-2719696793371279,0),(-1578815752440199,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (609,1899,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8308871817096864,-6381442145277109),(-2719696793371279,0),(-1641134762643901,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (609,1899,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14LRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14LRLL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR14LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLL : EfficientHigh.check ruleR14LRLL boxR14LRLL = true := by decide +kernel

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLL boxR14LRLL).symm.trans geometryR14LRLL) hit

def boxR14LRLR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14LRLRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14LRLRLL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR14LRLRLL : EfficientHigh.check ruleR14LRLRLL boxR14LRLRLL = true := by decide +kernel

theorem areaR14LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLL boxR14LRLRLL).symm.trans geometryR14LRLRLL) hit

def boxR14LRLRLR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LRLRLRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LRLRLRLL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14LRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR14LRLRLRLL : EfficientHigh.check ruleR14LRLRLRLL boxR14LRLRLRLL = true := by decide +kernel

theorem areaR14LRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRLL boxR14LRLRLRLL).symm.trans geometryR14LRLRLRLL) hit

def boxR14LRLRLRLR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14LRLRLRLR : FullHigh.Rule := .corner [⟨⟨59202952214899712,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨12854641823028224,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR14LRLRLRLR : EfficientHigh.check ruleR14LRLRLRLR boxR14LRLRLRLR = true := by decide +kernel

theorem areaR14LRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRLR boxR14LRLRLRLR).symm.trans geometryR14LRLRLRLR) hit

theorem areaR14LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLRL 1 hit with left | right
  · exact areaR14LRLRLRLL p w left
  · exact areaR14LRLRLRLR p w right

def boxR14LRLRLRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14LRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14LRLRLRR : EfficientHigh.check ruleR14LRLRLRR boxR14LRLRLRR = true := by decide +kernel

theorem areaR14LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRR boxR14LRLRLRR).symm.trans geometryR14LRLRLRR) hit

theorem areaR14LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLR 4 hit with left | right
  · exact areaR14LRLRLRL p w left
  · exact areaR14LRLRLRR p w right

theorem areaR14LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRL 8 hit with left | right
  · exact areaR14LRLRLL p w left
  · exact areaR14LRLRLR p w right

def boxR14LRLRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-3886445069410093),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LRLRR : EfficientHigh.check ruleR14LRLRR boxR14LRLRR = true := by decide +kernel

theorem areaR14LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRR boxR14LRLRR).symm.trans geometryR14LRLRR) hit

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLR 5 hit with left | right
  · exact areaR14LRLRL p w left
  · exact areaR14LRLRR p w right

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 7 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (609,1906,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def boxR15LRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def boxR15LRLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR15LRLLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR15LRLLLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR15LRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 3, 5, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRLLLL : EfficientHigh.check ruleR15LRLLLL boxR15LRLLLL = true := by decide +kernel

theorem areaR15LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLLL boxR15LRLLLL).symm.trans geometryR15LRLLLL) hit

def boxR15LRLLLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR15LRLLLR : FullHigh.Rule := .corner [⟨⟨5849691078420736,[9, 2, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨62716756925840640,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨3491146033666560,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR15LRLLLR : EfficientHigh.check ruleR15LRLLLR boxR15LRLLLR = true := by decide +kernel

theorem areaR15LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLLR boxR15LRLLLR).symm.trans geometryR15LRLLLR) hit

theorem areaR15LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLLL 8 hit with left | right
  · exact areaR15LRLLLL p w left
  · exact areaR15LRLLLR p w right

def boxR15LRLLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR15LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRLLR : EfficientHigh.check ruleR15LRLLR boxR15LRLLR = true := by decide +kernel

theorem areaR15LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLLR boxR15LRLLR).symm.trans geometryR15LRLLR) hit

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLL 5 hit with left | right
  · exact areaR15LRLLL p w left
  · exact areaR15LRLLR p w right

def boxR15LRLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LRLRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LRLRLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15LRLRLL : FullHigh.Rule := .corner [⟨⟨12670895493209856,[0, 9, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨59386698544718080,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LRLRLL : EfficientHigh.check ruleR15LRLRLL boxR15LRLRLL = true := by decide +kernel

theorem areaR15LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRLL boxR15LRLRLL).symm.trans geometryR15LRLRLL) hit

def boxR15LRLRLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRLRLRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRLRLRLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-5163366884717109),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR15LRLRLRLL : EfficientHigh.check ruleR15LRLRLRLL boxR15LRLRLRLL = true := by decide +kernel

theorem areaR15LRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRLRLL boxR15LRLRLRLL).symm.trans geometryR15LRLRLRLL) hit

def boxR15LRLRLRLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-5163366884717109,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15LRLRLRLR : EfficientHigh.check ruleR15LRLRLRLR boxR15LRLRLRLR = true := by decide +kernel

theorem areaR15LRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRLRLR boxR15LRLRLRLR).symm.trans geometryR15LRLRLRLR) hit

theorem areaR15LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRLRL 6 hit with left | right
  · exact areaR15LRLRLRLL p w left
  · exact areaR15LRLRLRLR p w right

def boxR15LRLRLRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LRLRLRR : EfficientHigh.check ruleR15LRLRLRR boxR15LRLRLRR = true := by decide +kernel

theorem areaR15LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRLRR boxR15LRLRLRR).symm.trans geometryR15LRLRLRR) hit

theorem areaR15LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRLR 4 hit with left | right
  · exact areaR15LRLRLRL p w left
  · exact areaR15LRLRLRR p w right

theorem areaR15LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRL 8 hit with left | right
  · exact areaR15LRLRLL p w left
  · exact areaR15LRLRLR p w right

def boxR15LRLRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LRLRRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15LRLRRL : EfficientHigh.check ruleR15LRLRRL boxR15LRLRRL = true := by decide +kernel

theorem areaR15LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRL boxR15LRLRRL).symm.trans geometryR15LRLRRL) hit

def boxR15LRLRRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRLRRRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRLRRRLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-5163366884717109),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LRLRRRLLL : Box := [(68384298269608258,69563337894946331),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-5163366884717109),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LRLRRRLLL : EfficientHigh.check ruleR15LRLRRRLLL boxR15LRLRRRLLL = true := by decide +kernel

theorem areaR15LRLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRRLLL boxR15LRLRRRLLL).symm.trans geometryR15LRLRRRLLL) hit

def boxR15LRLRRRLLR : Box := [(69563337894946331,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-5163366884717109),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (2,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) .done .done))) .done) .done))

theorem geometryR15LRLRRRLLR : EfficientHigh.check ruleR15LRLRRRLLR boxR15LRLRRRLLR = true := by decide +kernel

theorem areaR15LRLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRRLLR boxR15LRLRRRLLR).symm.trans geometryR15LRLRRRLLR) hit

theorem areaR15LRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRRRLL 0 hit with left | right
  · exact areaR15LRLRRRLLL p w left
  · exact areaR15LRLRRRLLR p w right

def boxR15LRLRRRLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-5163366884717109,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15LRLRRRLR : EfficientHigh.check ruleR15LRLRRRLR boxR15LRLRRRLR = true := by decide +kernel

theorem areaR15LRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRRLR boxR15LRLRRRLR).symm.trans geometryR15LRLRRRLR) hit

theorem areaR15LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRRRL 6 hit with left | right
  · exact areaR15LRLRRRLL p w left
  · exact areaR15LRLRRRLR p w right

def boxR15LRLRRRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LRLRRRR : EfficientHigh.check ruleR15LRLRRRR boxR15LRLRRRR = true := by decide +kernel

theorem areaR15LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRRR boxR15LRLRRRR).symm.trans geometryR15LRLRRRR) hit

theorem areaR15LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRRR 4 hit with left | right
  · exact areaR15LRLRRRL p w left
  · exact areaR15LRLRRRR p w right

theorem areaR15LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRR 8 hit with left | right
  · exact areaR15LRLRRL p w left
  · exact areaR15LRLRRR p w right

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLR 5 hit with left | right
  · exact areaR15LRLRL p w left
  · exact areaR15LRLRR p w right

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 7 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (609,1906,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0609B001
