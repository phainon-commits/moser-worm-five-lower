import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0593B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6054526749046212,-5919981710178518),(-679924198342820,0),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6054526749046212,-5919981710178518),(-679924198342820,0),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6054526749046212,-5919981710178518),(-679924198342820,0),(-6323616826781599,-6189071787913905),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (593,994,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-215146681974683)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (593,1057,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-5261244155850707,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (593,1150,9,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(334699873642845579,335142013502347357),(3537118876014220,5305678314021330),(2039772595028458,2379734694199868),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(334699873642845579,334920943572596468),(3537118876014220,5305678314021330),(2039772595028458,2379734694199868),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(63668139768255964,66026219018932111),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(2039772595028458,2379734694199868),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(2039772595028458,2209753644614163),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(63668139768255964,64847179393594037),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(2039772595028458,2209753644614163),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(64847179393594037,66026219018932111),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(2039772595028458,2209753644614163),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(334920943572596468,335142013502347357),(3537118876014220,5305678314021330),(2209753644614163,2379734694199868),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨37591828800610048,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨34465765237317888,[3, 5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (593,1155,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LLLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLLL : EfficientHigh.check ruleR04LLLL boxR04LLLL = true := by decide +kernel

theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLL boxR04LLLL).symm.trans geometryR04LLLL) hit

def boxR04LLLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLLR : EfficientHigh.check ruleR04LLLR boxR04LLLR = true := by decide +kernel

theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLR boxR04LLLR).symm.trans geometryR04LLLR) hit

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 5 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right

def boxR04LLR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LRL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LRLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRLL : EfficientHigh.check ruleR04LRLL boxR04LRLL = true := by decide +kernel

theorem areaR04LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLL boxR04LRLL).symm.trans geometryR04LRLL) hit

def boxR04LRLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRLR : EfficientHigh.check ruleR04LRLR boxR04LRLR = true := by decide +kernel

theorem areaR04LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLR boxR04LRLR).symm.trans geometryR04LRLR) hit

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRL 5 hit with left | right
  · exact areaR04LRLL p w left
  · exact areaR04LRLR p w right

def boxR04LRR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4929450437985441,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RLLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := by decide +kernel

theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit

def boxR04RLLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLLR : EfficientHigh.check ruleR04RLLR boxR04RLLR = true := by decide +kernel

theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLR boxR04RLLR).symm.trans geometryR04RLLR) hit

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 5 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right

def boxR04RLR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(5014440962778293,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RRL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(5014440962778293,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR04RRLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(5014440962778293,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(5014440962778293,5099431487571146),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(5014440962778293,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : tailAdaptiveView.lookup (593,1265,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05L : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLL : EfficientHigh.check ruleR05LLLL boxR05LLLL = true := by decide +kernel

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLL boxR05LLLL).symm.trans geometryR05LLLL) hit

def boxR05LLLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLLRL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLLRLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLLRLLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLLRLLL : EfficientHigh.check ruleR05LLLRLLL boxR05LLLRLLL = true := by decide +kernel

theorem areaR05LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLLL boxR05LLLRLLL).symm.trans geometryR05LLLRLLL) hit

def boxR05LLLRLLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRLLR : EfficientHigh.check ruleR05LLLRLLR boxR05LLLRLLR = true := by decide +kernel

theorem areaR05LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLLR boxR05LLLRLLR).symm.trans geometryR05LLLRLLR) hit

theorem areaR05LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRLL 6 hit with left | right
  · exact areaR05LLLRLLL p w left
  · exact areaR05LLLRLLR p w right

def boxR05LLLRLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRLR : EfficientHigh.check ruleR05LLLRLR boxR05LLLRLR = true := by decide +kernel

theorem areaR05LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLR boxR05LLLRLR).symm.trans geometryR05LLLRLR) hit

theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRL 6 hit with left | right
  · exact areaR05LLLRLL p w left
  · exact areaR05LLLRLR p w right

def boxR05LLLRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLLRRL : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LLLRRLL : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLLRRLL : EfficientHigh.check ruleR05LLLRRLL boxR05LLLRRLL = true := by decide +kernel

theorem areaR05LLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRLL boxR05LLLRRLL).symm.trans geometryR05LLLRRLL) hit

def boxR05LLLRRLR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRRLR : EfficientHigh.check ruleR05LLLRRLR boxR05LLLRRLR = true := by decide +kernel

theorem areaR05LLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRLR boxR05LLLRRLR).symm.trans geometryR05LLLRRLR) hit

theorem areaR05LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRRL 6 hit with left | right
  · exact areaR05LLLRRLL p w left
  · exact areaR05LLLRRLR p w right

def boxR05LLLRRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRRR : EfficientHigh.check ruleR05LLLRRR boxR05LLLRRR = true := by decide +kernel

theorem areaR05LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRR boxR05LLLRRR).symm.trans geometryR05LLLRRR) hit

theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRR 6 hit with left | right
  · exact areaR05LLLRRL p w left
  · exact areaR05LLLRRR p w right

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 0 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 5 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LRL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LRLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LRLRL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LRLRLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRLL : EfficientHigh.check ruleR05LRLRLL boxR05LRLRLL = true := by decide +kernel

theorem areaR05LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLL boxR05LRLRLL).symm.trans geometryR05LRLRLL) hit

def boxR05LRLRLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRLR : EfficientHigh.check ruleR05LRLRLR boxR05LRLRLR = true := by decide +kernel

theorem areaR05LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLR boxR05LRLRLR).symm.trans geometryR05LRLRLR) hit

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRL 6 hit with left | right
  · exact areaR05LRLRLL p w left
  · exact areaR05LRLRLR p w right

def boxR05LRLRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05LRLRRL : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR05LRLRRL : EfficientHigh.check ruleR05LRLRRL boxR05LRLRRL = true := by decide +kernel

theorem areaR05LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRL boxR05LRLRRL).symm.trans geometryR05LRLRRL) hit

def boxR05LRLRRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRRR : EfficientHigh.check ruleR05LRLRRR boxR05LRLRRR = true := by decide +kernel

theorem areaR05LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRR boxR05LRLRRR).symm.trans geometryR05LRLRRR) hit

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRR 6 hit with left | right
  · exact areaR05LRLRRL p w left
  · exact areaR05LRLRRR p w right

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 0 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 5 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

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

def boxR05R : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RLLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLLL : EfficientHigh.check ruleR05RLLL boxR05RLLL = true := by decide +kernel

theorem areaR05RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLL boxR05RLLL).symm.trans geometryR05RLLL) hit

def boxR05RLLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RLLRL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RLLRLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RLLRLLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RLLRLLL : EfficientHigh.check ruleR05RLLRLLL boxR05RLLRLLL = true := by decide +kernel

theorem areaR05RLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRLLL boxR05RLLRLLL).symm.trans geometryR05RLLRLLL) hit

def boxR05RLLRLLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLLRLLR : EfficientHigh.check ruleR05RLLRLLR boxR05RLLRLLR = true := by decide +kernel

theorem areaR05RLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRLLR boxR05RLLRLLR).symm.trans geometryR05RLLRLLR) hit

theorem areaR05RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRLL 6 hit with left | right
  · exact areaR05RLLRLLL p w left
  · exact areaR05RLLRLLR p w right

def boxR05RLLRLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLLRLR : EfficientHigh.check ruleR05RLLRLR boxR05RLLRLR = true := by decide +kernel

theorem areaR05RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRLR boxR05RLLRLR).symm.trans geometryR05RLLRLR) hit

theorem areaR05RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRL 6 hit with left | right
  · exact areaR05RLLRLL p w left
  · exact areaR05RLLRLR p w right

def boxR05RLLRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR05RLLRRL : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLLRRL : EfficientHigh.check ruleR05RLLRRL boxR05RLLRRL = true := by decide +kernel

theorem areaR05RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRL boxR05RLLRRL).symm.trans geometryR05RLLRRL) hit

def boxR05RLLRRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLLRRR : EfficientHigh.check ruleR05RLLRRR boxR05RLLRRR = true := by decide +kernel

theorem areaR05RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRR boxR05RLLRRR).symm.trans geometryR05RLLRRR) hit

theorem areaR05RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRR 6 hit with left | right
  · exact areaR05RLLRRL p w left
  · exact areaR05RLLRRR p w right

theorem areaR05RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLR 0 hit with left | right
  · exact areaR05RLLRL p w left
  · exact areaR05RLLRR p w right

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLL 5 hit with left | right
  · exact areaR05RLLL p w left
  · exact areaR05RLLR p w right

def boxR05RLR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4929450437985441,5014440962778293),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(5014440962778293,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : tailAdaptiveView.lookup (593,1265,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63668139768255964),(332931314204838469,333152384134589358),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR06L : Box := [(62489100142917890,63668139768255964),(332931314204838469,333152384134589358),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(62489100142917890,63668139768255964),(332931314204838469,333152384134589358),(3537118876014220,5305678314021330),(4929450437985441,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : tailAdaptiveView.lookup (593,1265,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4574531321501583,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(5099431487571146,5269412537156851),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RRLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(5099431487571146,5269412537156851),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLL : EfficientHigh.check ruleR07RRLL boxR07RRLL = true := by decide +kernel

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLL boxR07RRLL).symm.trans geometryR07RRLL) hit

def boxR07RRLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(5305678314021330,7074237752028440),(5099431487571146,5269412537156851),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRLR : EfficientHigh.check ruleR07RRLR boxR07RRLR = true := by decide +kernel

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLR boxR07RRLR).symm.trans geometryR07RRLR) hit

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 2 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,7074237752028440),(5269412537156851,5439393586742556),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR07RRRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(3537118876014220,5305678314021330),(5269412537156851,5439393586742556),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(62489100142917890,63668139768255964),(332489174345336692,332931314204838469),(5305678314021330,7074237752028440),(5269412537156851,5439393586742556),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 2 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : tailAdaptiveView.lookup (593,1265,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4574531321501583,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(62489100142917890,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RL : Box := [(62489100142917890,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,4419507289228326),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(62489100142917890,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(4419507289228326,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRL : Box := [(62489100142917890,63668139768255964),(332931314204838469,333152384134589358),(3537118876014220,7074237752028440),(4419507289228326,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,7074237752028440),(4419507289228326,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4419507289228326,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4419507289228326,4589488338814031),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RRRLL : EfficientHigh.check ruleR08RRRLL boxR08RRRLL = true := by decide +kernel

theorem areaR08RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLL boxR08RRRLL).symm.trans geometryR08RRRLL) hit

def boxR08RRRLR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4589488338814031,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4589488338814031,4674478863606883),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4589488338814031,4674478863606883),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RRRLRLL : EfficientHigh.check ruleR08RRRLRLL boxR08RRRLRLL = true := by decide +kernel

theorem areaR08RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRLL boxR08RRRLRLL).symm.trans geometryR08RRRLRLL) hit

def boxR08RRRLRLR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4589488338814031,4674478863606883),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRLRL : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4589488338814031,4674478863606883),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRLRL : EfficientHigh.check ruleR08RRRLRLRL boxR08RRRLRLRL = true := by decide +kernel

theorem areaR08RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRLRL boxR08RRRLRLRL).symm.trans geometryR08RRRLRLRL) hit

def boxR08RRRLRLRR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4589488338814031,4674478863606883),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRLRR : EfficientHigh.check ruleR08RRRLRLRR boxR08RRRLRLRR = true := by decide +kernel

theorem areaR08RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRLRR boxR08RRRLRLRR).symm.trans geometryR08RRRLRLRR) hit

theorem areaR08RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRLR 5 hit with left | right
  · exact areaR08RRRLRLRL p w left
  · exact areaR08RRRLRLRR p w right

theorem areaR08RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRL 0 hit with left | right
  · exact areaR08RRRLRLL p w left
  · exact areaR08RRRLRLR p w right

def boxR08RRRLRR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRRL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRRLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRRLL : EfficientHigh.check ruleR08RRRLRRLL boxR08RRRLRRLL = true := by decide +kernel

theorem areaR08RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLL boxR08RRRLRRLL).symm.trans geometryR08RRRLRRLL) hit

def boxR08RRRLRRLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRRLRL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRRLRLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRLRRLRLLL : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRRLRRLRLLL : EfficientHigh.check ruleR08RRRLRRLRLLL boxR08RRRLRRLRLLL = true := by decide +kernel

theorem areaR08RRRLRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLRLLL boxR08RRRLRRLRLLL).symm.trans geometryR08RRRLRRLRLLL) hit

def boxR08RRRLRRLRLLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRRLRLLR : EfficientHigh.check ruleR08RRRLRRLRLLR boxR08RRRLRRLRLLR = true := by decide +kernel

theorem areaR08RRRLRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLRLLR boxR08RRRLRRLRLLR).symm.trans geometryR08RRRLRRLRLLR) hit

theorem areaR08RRRLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRLRLL 6 hit with left | right
  · exact areaR08RRRLRRLRLLL p w left
  · exact areaR08RRRLRRLRLLR p w right

def boxR08RRRLRRLRLR : Box := [(62489100142917890,62783860049252408),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5112711476972357,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLRRLRLR : EfficientHigh.check ruleR08RRRLRRLRLR boxR08RRRLRRLRLR = true := by decide +kernel

theorem areaR08RRRLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLRLR boxR08RRRLRRLRLR).symm.trans geometryR08RRRLRRLRLR) hit

theorem areaR08RRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRLRL 6 hit with left | right
  · exact areaR08RRRLRRLRLL p w left
  · exact areaR08RRRLRRLRLR p w right

def boxR08RRRLRRLRR : Box := [(62783860049252408,63078619955586927),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR08RRRLRRLRR : EfficientHigh.check ruleR08RRRLRRLRR boxR08RRRLRRLRR = true := by decide +kernel

theorem areaR08RRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRLRR boxR08RRRLRRLRR).symm.trans geometryR08RRRLRRLRR) hit

theorem areaR08RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRLR 0 hit with left | right
  · exact areaR08RRRLRRLRL p w left
  · exact areaR08RRRLRRLRR p w right

theorem areaR08RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRRL 5 hit with left | right
  · exact areaR08RRRLRRLL p w left
  · exact areaR08RRRLRRLR p w right

def boxR08RRRLRRR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(3537118876014220,5305678314021330),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08RRRLRRR : EfficientHigh.check ruleR08RRRLRRR boxR08RRRLRRR = true := by decide +kernel

theorem areaR08RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLRRR boxR08RRRLRRR).symm.trans geometryR08RRRLRRR) hit

theorem areaR08RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLRR 0 hit with left | right
  · exact areaR08RRRLRRL p w left
  · exact areaR08RRRLRRR p w right

theorem areaR08RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLR 3 hit with left | right
  · exact areaR08RRRLRL p w left
  · exact areaR08RRRLRR p w right

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRL 3 hit with left | right
  · exact areaR08RRRLL p w left
  · exact areaR08RRRLR p w right

def boxR08RRRR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4419507289228326,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRRL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4419507289228326,4589488338814031),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08RRRRL : EfficientHigh.check ruleR08RRRRL boxR08RRRRL = true := by decide +kernel

theorem areaR08RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRL boxR08RRRRL).symm.trans geometryR08RRRRL) hit

def boxR08RRRRR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4589488338814031,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRRRL : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4589488338814031,4674478863606883),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRRRL : FullHigh.Rule := .corner [⟨⟨66066023446070528,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5991570591857408,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RRRRRL : EfficientHigh.check ruleR08RRRRRL boxR08RRRRRL = true := by decide +kernel

theorem areaR08RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRL boxR08RRRRRL).symm.trans geometryR08RRRRRL) hit

def boxR08RRRRRR : Box := [(62489100142917890,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRRRRL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR08RRRRRRLL : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRRRRRLL : EfficientHigh.check ruleR08RRRRRRLL boxR08RRRRRRLL = true := by decide +kernel

theorem areaR08RRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRRLL boxR08RRRRRRLL).symm.trans geometryR08RRRRRRLL) hit

def boxR08RRRRRRLR : Box := [(62489100142917890,63078619955586927),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRRRRRLR : EfficientHigh.check ruleR08RRRRRRLR boxR08RRRRRRLR = true := by decide +kernel

theorem areaR08RRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRRLR boxR08RRRRRRLR).symm.trans geometryR08RRRRRRLR) hit

theorem areaR08RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRRL 5 hit with left | right
  · exact areaR08RRRRRRLL p w left
  · exact areaR08RRRRRRLR p w right

def boxR08RRRRRRR : Box := [(63078619955586927,63668139768255964),(333152384134589358,333373454064340247),(5305678314021330,7074237752028440),(4674478863606883,4759469388399736),(-4439986282633889,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08RRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RRRRRRR : EfficientHigh.check ruleR08RRRRRRR boxR08RRRRRRR = true := by decide +kernel

theorem areaR08RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRRRR boxR08RRRRRRR).symm.trans geometryR08RRRRRRR) hit

theorem areaR08RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRRR 0 hit with left | right
  · exact areaR08RRRRRRL p w left
  · exact areaR08RRRRRRR p w right

theorem areaR08RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRR 3 hit with left | right
  · exact areaR08RRRRRL p w left
  · exact areaR08RRRRRR p w right

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRR 3 hit with left | right
  · exact areaR08RRRRL p w left
  · exact areaR08RRRRR p w right

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 2 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : tailAdaptiveView.lookup (593,1265,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4574531321501583,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : tailAdaptiveView.lookup (593,1265,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60720540704910780,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5112711476972357),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxR10L : Box := [(60720540704910780,61015300611245298),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5112711476972357),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨6673009007338752,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21389139039435264,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨43995445991153920,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5112711476972357),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxR10RL : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxR10RLL : Box := [(61015300611245298,61310060517579817),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨6673009007338752,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21389139039435264,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨43995445991153920,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxR10RLRL : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,4421398595017775),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def boxR10RLRRL : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def boxR10RLRRLL : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-1019886297514230),(-5381801554707744,-5247256515840051),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def boxR10RLRRLLL : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4910893918670817),(-1359848396685640,-1019886297514230),(-5381801554707744,-5247256515840051),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleR10RLRRLLL : FullHigh.Rule := .corner [⟨⟨6673009007338752,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21389139039435264,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨43995445991153920,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RLRRLLL : EfficientHigh.check ruleR10RLRRLLL boxR10RLRRLLL = true := by decide +kernel

theorem areaR10RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRLLL boxR10RLRRLLL).symm.trans geometryR10RLRRLLL) hit

def boxR10RLRRLLR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4910893918670817,-4843621399236970),(-1359848396685640,-1019886297514230),(-5381801554707744,-5247256515840051),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleR10RLRRLLR : FullHigh.Rule := .corner [⟨⟨33343488248582912,[10, 1, 4, 5, 0, 9, 2]⟩,.terminal⟩,⟨⟨9427823117428992,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨29286282671916032,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RLRRLLR : EfficientHigh.check ruleR10RLRRLLR boxR10RLRRLLR = true := by decide +kernel

theorem areaR10RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRLLR boxR10RLRRLLR).symm.trans geometryR10RLRRLLR) hit

theorem areaR10RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRLL 4 hit with left | right
  · exact areaR10RLRRLLL p w left
  · exact areaR10RLRRLLR p w right

def boxR10RLRRLR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1019886297514230,-679924198342820),(-5381801554707744,-5247256515840051),(0,169981049585704),(-1614540466412324,-1076360310941549)]

def ruleR10RLRRLR : FullHigh.Rule := .corner [⟨⟨6673009007338752,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21389139039435264,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨43995445991153920,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RLRRLR : EfficientHigh.check ruleR10RLRRLR boxR10RLRRLR = true := by decide +kernel

theorem areaR10RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRLR boxR10RLRRLR).symm.trans geometryR10RLRRLR) hit

theorem areaR10RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRL 5 hit with left | right
  · exact areaR10RLRRLL p w left
  · exact areaR10RLRRLR p w right

def boxR10RLRRR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(169981049585704,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleR10RLRRR : FullHigh.Rule := .corner [⟨⟨6673009007338752,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21389139039435264,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨43995445991153920,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RLRRR : EfficientHigh.check ruleR10RLRRR boxR10RLRRR = true := by decide +kernel

theorem areaR10RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRR boxR10RLRRR).symm.trans geometryR10RLRRR) hit

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRR 7 hit with left | right
  · exact areaR10RLRRL p w left
  · exact areaR10RLRRR p w right

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 2 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,3739583090885507),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5247256515840051,-5112711476972357),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨6673009007338752,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21389139039435264,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨43995445991153920,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : tailAdaptiveView.lookup (593,1287,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61015300611245298,61310060517579817),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(61015300611245298,61310060517579817),(335584153361849134,335805223291600023),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLRL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-1359848396685640,-679924198342820),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-679924198342820,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 5 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-4978166438104664,-4843621399236970),(-1359848396685640,0),(-5247256515840051,-5112711476972357),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : tailAdaptiveView.lookup (593,1292,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61015300611245298,61310060517579817),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5439393586742556),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(61015300611245298,61310060517579817),(335584153361849134,335805223291600023),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RLRL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-5112711476972357,-4978166438104664),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-5112711476972357,-4978166438104664),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RLRRL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-5112711476972357,-4978166438104664),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RLRRLL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RLRRLLL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-679924198342820,-339962099171410),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12RLRRLLLL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-679924198342820,-339962099171410),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR12RLRRLLLLL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-679924198342820,-509943148757115),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRLLLLL : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR12RLRRLLLLL : EfficientHigh.check ruleR12RLRRLLLLL boxR12RLRRLLLLL = true := by decide +kernel

theorem areaR12RLRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLLLLL boxR12RLRRLLLLL).symm.trans geometryR12RLRRLLLLL) hit

def boxR12RLRRLLLLR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-509943148757115,-339962099171410),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def boxR12RLRRLLLLRL : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-509943148757115,-424952623964263),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRLLLLRL : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR12RLRRLLLLRL : EfficientHigh.check ruleR12RLRRLLLLRL boxR12RLRRLLLLRL = true := by decide +kernel

theorem areaR12RLRRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLLLLRL boxR12RLRRLLLLRL).symm.trans geometryR12RLRRLLLLRL) hit

def boxR12RLRRLLLLRR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-424952623964263,-339962099171410),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRLLLLRR : FullHigh.Rule := .corner [⟨⟨37778971501103616,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨34278622536824320,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRLLLLRR : EfficientHigh.check ruleR12RLRRLLLLRR boxR12RLRRLLLLRR = true := by decide +kernel

theorem areaR12RLRRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLLLLRR boxR12RLRRLLLLRR).symm.trans geometryR12RLRRLLLLRR) hit

theorem areaR12RLRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLLLLR 5 hit with left | right
  · exact areaR12RLRRLLLLRL p w left
  · exact areaR12RLRRLLLLRR p w right

theorem areaR12RLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLLLL 5 hit with left | right
  · exact areaR12RLRRLLLLL p w left
  · exact areaR12RLRRLLLLR p w right

def boxR12RLRRLLLR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-679924198342820,-339962099171410),(-5381801554707744,-5247256515840051),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRLLLR : EfficientHigh.check ruleR12RLRRLLLR boxR12RLRRLLLR = true := by decide +kernel

theorem areaR12RLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLLLR boxR12RLRRLLLR).symm.trans geometryR12RLRRLLLR) hit

theorem areaR12RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLLL 7 hit with left | right
  · exact areaR12RLRRLLLL p w left
  · exact areaR12RLRRLLLR p w right

def boxR12RLRRLLR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4844459913192588),(-5112711476972357,-4978166438104664),(-339962099171410,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRLLR : FullHigh.Rule := .corner [⟨⟨20615763134541056,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨51441830903386880,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRLLR : EfficientHigh.check ruleR12RLRRLLR boxR12RLRRLLR = true := by decide +kernel

theorem areaR12RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLLR boxR12RLRRLLR).symm.trans geometryR12RLRRLLR) hit

theorem areaR12RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLL 5 hit with left | right
  · exact areaR12RLRRLLL p w left
  · exact areaR12RLRRLLR p w right

def boxR12RLRRLR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4844459913192588,4929450437985441),(-5112711476972357,-4978166438104664),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRLR : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRLR : EfficientHigh.check ruleR12RLRRLR boxR12RLRRLR = true := by decide +kernel

theorem areaR12RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLR boxR12RLRRLR).symm.trans geometryR12RLRRLR) hit

theorem areaR12RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRL 3 hit with left | right
  · exact areaR12RLRRLL p w left
  · exact areaR12RLRRLR p w right

def boxR12RLRRR : Box := [(61015300611245298,61310060517579817),(335805223291600023,336026293221350912),(3537118876014220,5305678314021330),(4929450437985441,5099431487571146),(-5112711476972357,-4978166438104664),(-679924198342820,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RLRRR : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLRRR : EfficientHigh.check ruleR12RLRRR boxR12RLRRR = true := by decide +kernel

theorem areaR12RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRR boxR12RLRRR).symm.trans geometryR12RLRRR) hit

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRR 3 hit with left | right
  · exact areaR12RLRRL p w left
  · exact areaR12RLRRR p w right

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 5 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61015300611245298,61310060517579817),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-5112711476972357,-4978166438104664),(-1359848396685640,0),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨47369835077993984,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨24687758959933952,[0, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : tailAdaptiveView.lookup (593,1292,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨32460010071181824,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨39597583966746112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(3537118876014220,4421398595017775),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRLL : EfficientHigh.check ruleR13LRLL boxR13LRLL = true := by decide +kernel

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLL boxR13LRLL).symm.trans geometryR13LRLL) hit

def boxR13LRLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRLRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRLRLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-849905247928525,-764914723135673),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRLRLL : FullHigh.Rule := .corner [⟨⟨32769684983391744,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨27580767727308544,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨11707141327227648,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR13LRLRLL : EfficientHigh.check ruleR13LRLRLL boxR13LRLRLL = true := by decide +kernel

theorem areaR13LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRLL boxR13LRLRLL).symm.trans geometryR13LRLRLL) hit

def boxR13LRLRLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-764914723135673,-679924198342820),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRLRLRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,335363083432098245),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-764914723135673,-679924198342820),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRLRLRL : FullHigh.Rule := .corner [⟨⟨32894109129253888,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨27570476690471936,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨11593008218202112,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR13LRLRLRL : EfficientHigh.check ruleR13LRLRLRL boxR13LRLRLRL = true := by decide +kernel

theorem areaR13LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRLRL boxR13LRLRLRL).symm.trans geometryR13LRLRLRL) hit

def boxR13LRLRLRR : Box := [(61310060517579817,62489100142917890),(335363083432098245,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-764914723135673,-679924198342820),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRLRLRRL : Box := [(61310060517579817,62489100142917890),(335363083432098245,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-764914723135673,-679924198342820),(-5381801554707744,-5314529035273898),(0,339962099171409),(-1614540466412324,-1076360310941549)]

def ruleR13LRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLRLRRL : EfficientHigh.check ruleR13LRLRLRRL boxR13LRLRLRRL = true := by decide +kernel

theorem areaR13LRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRLRRL boxR13LRLRLRRL).symm.trans geometryR13LRLRLRRL) hit

def boxR13LRLRLRRR : Box := [(61310060517579817,62489100142917890),(335363083432098245,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-764914723135673,-679924198342820),(-5381801554707744,-5314529035273898),(339962099171409,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR13LRLRLRRR : EfficientHigh.check ruleR13LRLRLRRR boxR13LRLRLRRR = true := by decide +kernel

theorem areaR13LRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRLRRR boxR13LRLRLRRR).symm.trans geometryR13LRLRLRRR) hit

theorem areaR13LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLRLRR 7 hit with left | right
  · exact areaR13LRLRLRRL p w left
  · exact areaR13LRLRLRRR p w right

theorem areaR13LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLRLR 1 hit with left | right
  · exact areaR13LRLRLRL p w left
  · exact areaR13LRLRLRR p w right

theorem areaR13LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLRL 5 hit with left | right
  · exact areaR13LRLRLL p w left
  · exact areaR13LRLRLR p w right

def boxR13LRLRR : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5314529035273898,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRLRR : FullHigh.Rule := .corner [⟨⟨32460010071181824,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨39597583966746112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LRLRR : EfficientHigh.check ruleR13LRLRR boxR13LRLRR = true := by decide +kernel

theorem areaR13LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRR boxR13LRLRR).symm.trans geometryR13LRLRR) hit

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLR 6 hit with left | right
  · exact areaR13LRLRL p w left
  · exact areaR13LRLRR p w right

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 2 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(61310060517579817,62489100142917890),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(4929450437985441,5099431487571146),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨32460010071181824,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨39597583966746112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RL : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RLL : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,4929450437985441),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RLLL : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,4421398595017775),(4759469388399736,4929450437985441),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLLL : EfficientHigh.check ruleR13RLLL boxR13RLLL = true := by decide +kernel

theorem areaR13RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLL boxR13RLLL).symm.trans geometryR13RLLL) hit

def boxR13RLLR : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RLLRL : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5314529035273898),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RLLRL : EfficientHigh.check ruleR13RLLRL boxR13RLLRL = true := by decide +kernel

theorem areaR13RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRL boxR13RLLRL).symm.trans geometryR13RLLRL) hit

def boxR13RLLRR : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(4421398595017775,5305678314021330),(4759469388399736,4929450437985441),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5314529035273898,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RLLRR : FullHigh.Rule := .corner [⟨⟨32460010071181824,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨39597583966746112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RLLRR : EfficientHigh.check ruleR13RLLRR boxR13RLLRR = true := by decide +kernel

theorem areaR13RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRR boxR13RLLRR).symm.trans geometryR13RLLRR) hit

theorem areaR13RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLR 6 hit with left | right
  · exact areaR13RLLRL p w left
  · exact areaR13RLLRR p w right

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLL 2 hit with left | right
  · exact areaR13RLLL p w left
  · exact areaR13RLLR p w right

def boxR13RLR : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4929450437985441,5099431487571146),(-4978166438104664,-4910893918670817),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨32460010071181824,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨39597583966746112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-4910893918670817,-4843621399236970),(-849905247928525,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨6184632161187328,[6, 2, 10, 1, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨25640390871072256,[6, 2, 1, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨40232571005668352,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : tailAdaptiveView.lookup (593,1306,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61899580330248853,62489100142917890),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(4079545190056917,4249526239642621),(-4797447613553405,-4305441243766195),(-1529829446271345,-1359848396685640),(-5112711476972357,-4843621399236970),(0,679924198342819),(-1905146581439466,-1076360310941549)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (593,1366,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,59541501079572706),(335142013502347357,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4574531321501583,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4574531321501583),(0,2518023080041837),(-1517934291237554,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (593,1387,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0593B001
