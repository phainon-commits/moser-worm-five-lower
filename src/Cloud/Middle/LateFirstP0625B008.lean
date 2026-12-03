import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨55048285976543232,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨11142164599887616,[0, 2, 7, 10, 11, 3, 5]⟩,.terminal⟩,⟨⟨5867143461497088,[5, 0, 9, 2, 10, 11, 3]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (625,5948,8,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(331604894626333137,332489174345336692),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-6845669591986758),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (625,6234,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(68384298269608258,70742377520284405),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨54633369685924608,[0, 2, 7, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨17424224352003328,[3, 5, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (625,6289,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-6458161865649292,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(0,679924198342819),(-1076360310941549,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨18214728723022080,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨1553564045181184,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨32256855049304832,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨20032446220419840,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (625,6299,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-6458161865649292,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨36360323246206464,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨4857643965153536,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨30839626826567936,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (625,6299,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-6458161865649292,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1359848396685639,2039772595028458),(-1076360310941549,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨36360323246206464,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨4857643965153536,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨30839626826567936,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (625,6299,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-6458161865649292,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1359848396685639,2039772595028458),(-1076360310941549,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (625,6299,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (625,6404,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5436597031517945,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (625,6428,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def boxR09LL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLL : Box := [(63668139768255964,66026219018932111),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit

def boxR09LLR : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLRL : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LLRL : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRL : EfficientHigh.check ruleR09LLRL boxR09LLRL = true := by decide +kernel

theorem areaR09LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRL boxR09LLRL).symm.trans geometryR09LLRL) hit

def boxR09LLRR : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLRRL : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLRRLL : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLRRLLL : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(0,339962099171409),(-1076360310941549,0)]

def ruleR09LLRRLLL : FullHigh.Rule := .corner [⟨⟨32949189387121920,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨39108404650806016,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,.terminal⟩] .done

theorem geometryR09LLRRLLL : EfficientHigh.check ruleR09LLRRLLL boxR09LLRRLLL = true := by decide +kernel

theorem areaR09LLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRRLLL boxR09LLRRLLL).symm.trans geometryR09LLRRLLL) hit

def boxR09LLRRLLR : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,169981049585704),(-5381801554707744,-5247256515840051),(339962099171409,679924198342819),(-1076360310941549,0)]

def ruleR09LLRRLLR : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRRLLR : EfficientHigh.check ruleR09LLRRLLR boxR09LLRRLLR = true := by decide +kernel

theorem areaR09LLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRRLLR boxR09LLRRLLR).symm.trans geometryR09LLRRLLR) hit

theorem areaR09LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLRRLL 7 hit with left | right
  · exact areaR09LLRRLLL p w left
  · exact areaR09LLRRLLR p w right

def boxR09LLRRLR : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(169981049585704,339962099171409),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LLRRLR : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRRLR : EfficientHigh.check ruleR09LLRRLR boxR09LLRRLR = true := by decide +kernel

theorem areaR09LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRRLR boxR09LLRRLR).symm.trans geometryR09LLRRLR) hit

theorem areaR09LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLRRL 5 hit with left | right
  · exact areaR09LLRRLL p w left
  · exact areaR09LLRRLR p w right

def boxR09LLRRR : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5247256515840051,-5112711476972357),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LLRRR : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRRR : EfficientHigh.check ruleR09LLRRR boxR09LLRRR = true := by decide +kernel

theorem areaR09LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRRR boxR09LLRRR).symm.trans geometryR09LLRRR) hit

theorem areaR09LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLRR 6 hit with left | right
  · exact areaR09LLRRL p w left
  · exact areaR09LLRRR p w right

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLR 3 hit with left | right
  · exact areaR09LLRL p w left
  · exact areaR09LLRR p w right

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-5112711476972357),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(339962099171409,679924198342819),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (625,6518,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(8839014578456653,9518938776799473),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨43857804424736768,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨28199789613191168,[2, 1, 11, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (625,6535,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(334699873642845579,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(61310060517579817,61899580330248853),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(61310060517579817,61604820423914335),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LLLL : Box := [(61310060517579817,61604820423914335),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LLLL : EfficientHigh.check ruleR11LLLL boxR11LLLL = true := by decide +kernel

theorem areaR11LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLL boxR11LLLL).symm.trans geometryR11LLLL) hit

def boxR11LLLR : Box := [(61310060517579817,61604820423914335),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]

def ruleR11LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLLR : EfficientHigh.check ruleR11LLLR boxR11LLLR = true := by decide +kernel

theorem areaR11LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLR boxR11LLLR).symm.trans geometryR11LLLR) hit

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLL 8 hit with left | right
  · exact areaR11LLLL p w left
  · exact areaR11LLLR p w right

def boxR11LLR : Box := [(61604820423914335,61899580330248853),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61899580330248853,62489100142917890),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,62489100142917890),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(61310060517579817,61899580330248853),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(61310060517579817,61604820423914335),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLLL : Box := [(61310060517579817,61604820423914335),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(61310060517579817,61604820423914335),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]

def ruleR11RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RLLR : EfficientHigh.check ruleR11RLLR boxR11RLLR = true := by decide +kernel

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLR boxR11RLLR).symm.trans geometryR11RLLR) hit

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 8 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(61604820423914335,61899580330248853),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLRL : Box := [(61604820423914335,61899580330248853),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(61604820423914335,61899580330248853),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 8 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61899580330248853,62489100142917890),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : tailAdaptiveView.lookup (625,6555,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(334699873642845579,335142013502347357),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-4910893918670817,-4843621399236970),(1359848396685639,1699810495857048),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : tailAdaptiveView.lookup (625,6555,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5785436671310825),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5785436671310825,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨39672841096728576,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨32384752941199360,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨39672841096728576,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨32384752941199360,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (625,6661,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(8839014578456653,9518938776799473),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5785436671310825),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(8839014578456653,9518938776799473),(-5650891632443131,-5516346593575438),(1359848396685639,2719696793371278),(-5919981710178518,-5785436671310825),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨44353749309714176,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨27703844728213760,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(8839014578456653,9518938776799473),(-5516346593575438,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5785436671310825),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (625,6668,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(61310060517579817,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨32745185663595520,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17501334682950144,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10002655181699584,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6410152273453056,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5398266236229632,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨32745185663595520,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17501334682950144,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10002655181699584,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6410152273453056,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5398266236229632,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (625,6710,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B008
