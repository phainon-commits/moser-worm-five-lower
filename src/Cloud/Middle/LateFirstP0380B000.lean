import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0380B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4703695639678477,6179226919128473),(0,2719696793371278),(-1256398371373133,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (380,150,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4703998281573437,6192525868684113),(0,2719696793371278),(-1258325191437707,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (380,150,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4893297183990775,6434370609825789),(0,2719696793371278),(-1666138027199122,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (380,150,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4892842500572396,6436827773782482),(0,2719696793371278),(-1624170243279552,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (380,150,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)]

def boxR04L : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9178976677628063),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(9178976677628063,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)]

def boxR04RL : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,3537118876014220),(9178976677628063,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9178976677628063,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (380,155,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(1796031207939711,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (380,174,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,7253786510795013),(0,5439393586742556),(-3885075254547433,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (380,195,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(15638256561884849,16318180760227669),(3767261088295419,4305441243766194),(5839397541038081,10878787173485113),(4305441243766194,6699312692160383),(0,5439393586742556),(-3845081128128561,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (380,196,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,6974734830971853),(0,5439393586742556),(-3866340280097571,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (380,196,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(0,5439393586742556),(-3375332628563727,0)]

def boxR09L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(0,5439393586742556),(-3375332628563727,0)]

def boxR09LL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(0,2719696793371278),(-3375332628563727,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,0)]

def boxR09LRL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4036351166030806),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit

def boxR09LRR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,0)]

def boxR09LRRL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,-1687666314281864)]

def ruleR09LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRL : EfficientHigh.check ruleR09LRRL boxR09LRRL = true := by decide +kernel

theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRL boxR09LRRL).symm.trans geometryR09LRRL) hit

def boxR09LRRR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09LRRRL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09LRRRLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09LRRRLLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(0,3537118876014220),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09LRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRRLLL : EfficientHigh.check ruleR09LRRRLLL boxR09LRRRLLL = true := by decide +kernel

theorem areaR09LRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLLL boxR09LRRRLLL).symm.trans geometryR09LRRRLLL) hit

def boxR09LRRRLLR : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09LRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LRRRLLR : EfficientHigh.check ruleR09LRRRLLR boxR09LRRRLLR = true := by decide +kernel

theorem areaR09LRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLLR boxR09LRRRLLR).symm.trans geometryR09LRRRLLR) hit

theorem areaR09LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRRLL 2 hit with left | right
  · exact areaR09LRRRLLL p w left
  · exact areaR09LRRRLLR p w right

def boxR09LRRRLR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09LRRRLRL : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,3537118876014220),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09LRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRRLRL : EfficientHigh.check ruleR09LRRRLRL boxR09LRRRLRL = true := by decide +kernel

theorem areaR09LRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLRL boxR09LRRRLRL).symm.trans geometryR09LRRRLRL) hit

def boxR09LRRRLRR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09LRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRRLRR : EfficientHigh.check ruleR09LRRRLRR boxR09LRRRLRR = true := by decide +kernel

theorem areaR09LRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLRR boxR09LRRRLRR).symm.trans geometryR09LRRRLRR) hit

theorem areaR09LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRRLR 2 hit with left | right
  · exact areaR09LRRRLRL p w left
  · exact areaR09LRRRLRR p w right

theorem areaR09LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRRL 1 hit with left | right
  · exact areaR09LRRRLL p w left
  · exact areaR09LRRRLR p w right

def boxR09LRRRR : Box := [(2947599063345182,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRRRR : EfficientHigh.check ruleR09LRRRR boxR09LRRRR = true := by decide +kernel

theorem areaR09LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRR boxR09LRRRR).symm.trans geometryR09LRRRR) hit

theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRR 0 hit with left | right
  · exact areaR09LRRRL p w left
  · exact areaR09LRRRR p w right

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 8 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(0,5439393586742556),(-3375332628563727,0)]

def boxR09RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(0,2719696793371278),(-3375332628563727,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,0)]

def boxR09RRL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4036351166030806),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,0)]

def boxR09RRRL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-3375332628563727,-1687666314281864)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09RRRRL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09RRRRLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09RRRRLLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(0,3537118876014220),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09RRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRLLL : EfficientHigh.check ruleR09RRRRLLL boxR09RRRRLLL = true := by decide +kernel

theorem areaR09RRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLLL boxR09RRRRLLL).symm.trans geometryR09RRRRLLL) hit

def boxR09RRRRLLR : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09RRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRRRLLR : EfficientHigh.check ruleR09RRRRLLR boxR09RRRRLLR = true := by decide +kernel

theorem areaR09RRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLLR boxR09RRRRLLR).symm.trans geometryR09RRRRLLR) hit

theorem areaR09RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRLL 2 hit with left | right
  · exact areaR09RRRRLLL p w left
  · exact areaR09RRRRLLR p w right

def boxR09RRRRLR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def boxR09RRRRLRL : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,3537118876014220),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRLRL : EfficientHigh.check ruleR09RRRRLRL boxR09RRRRLRL = true := by decide +kernel

theorem areaR09RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLRL boxR09RRRRLRL).symm.trans geometryR09RRRRLRL) hit

def boxR09RRRRLRR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09RRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRLRR : EfficientHigh.check ruleR09RRRRLRR boxR09RRRRLRR = true := by decide +kernel

theorem areaR09RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLRR boxR09RRRRLRR).symm.trans geometryR09RRRRLRR) hit

theorem areaR09RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRLR 2 hit with left | right
  · exact areaR09RRRRLRL p w left
  · exact areaR09RRRRLRR p w right

theorem areaR09RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRL 1 hit with left | right
  · exact areaR09RRRRLL p w left
  · exact areaR09RRRRLR p w right

def boxR09RRRRR : Box := [(2947599063345182,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13653381405162158),(4305441243766194,7299669904374604),(2719696793371278,5439393586742556),(-1687666314281864,0)]

def ruleR09RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRRR : EfficientHigh.check ruleR09RRRRR boxR09RRRRR = true := by decide +kernel

theorem areaR09RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRR boxR09RRRRR).symm.trans geometryR09RRRRR) hit

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRR 0 hit with left | right
  · exact areaR09RRRRL p w left
  · exact areaR09RRRRR p w right

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 8 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (380,202,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,3767261088295419),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLLLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLLLLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10RLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLLLL : EfficientHigh.check ruleR10RLLLLL boxR10RLLLLL = true := by decide +kernel

theorem areaR10RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLLL boxR10RLLLLL).symm.trans geometryR10RLLLLL) hit

def boxR10RLLLLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RLLLLRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4036351166030806),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10RLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLLLLRL : EfficientHigh.check ruleR10RLLLLRL boxR10RLLLLRL = true := by decide +kernel

theorem areaR10RLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLLRL boxR10RLLLLRL).symm.trans geometryR10RLLLLRL) hit

def boxR10RLLLLRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10RLLLLRR : FullHigh.Rule := .corner [⟨⟨27864375449966336,[6, 4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨44193218587961600,[6, 4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10RLLLLRR : EfficientHigh.check ruleR10RLLLLRR boxR10RLLLLRR = true := by decide +kernel

theorem areaR10RLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLLRR boxR10RLLLLRR).symm.trans geometryR10RLLLLRR) hit

theorem areaR10RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLLLR 4 hit with left | right
  · exact areaR10RLLLLRL p w left
  · exact areaR10RLLLLRR p w right

theorem areaR10RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLLL 7 hit with left | right
  · exact areaR10RLLLLL p w left
  · exact areaR10RLLLLR p w right

def boxR10RLLLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLLR : EfficientHigh.check ruleR10RLLLR boxR10RLLLR = true := by decide +kernel

theorem areaR10RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLLR boxR10RLLLR).symm.trans geometryR10RLLLR) hit

theorem areaR10RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLL 5 hit with left | right
  · exact areaR10RLLLL p w left
  · exact areaR10RLLLR p w right

def boxR10RLLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLR : EfficientHigh.check ruleR10RLLR boxR10RLLR = true := by decide +kernel

theorem areaR10RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLR boxR10RLLR).symm.trans geometryR10RLLR) hit

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLL 2 hit with left | right
  · exact areaR10RLLL p w left
  · exact areaR10RLLR p w right

def boxR10RLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,14148475504056880),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLLLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10RLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.rotate 7 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (2,0) .done .done) .done) .done) .done))

theorem geometryR10RLRLLLL : EfficientHigh.check ruleR10RLRLLLL boxR10RLRLLLL = true := by decide +kernel

theorem areaR10RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLLLL boxR10RLRLLLL).symm.trans geometryR10RLRLLLL) hit

def boxR10RLRLLLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLLLRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRLLLRL : EfficientHigh.check ruleR10RLRLLLRL boxR10RLRLLLRL = true := by decide +kernel

theorem areaR10RLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLLLRL boxR10RLRLLLRL).symm.trans geometryR10RLRLLLRL) hit

def boxR10RLRLLLRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLRLLLRRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4036351166030806),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLRLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRLLLRRL : EfficientHigh.check ruleR10RLRLLLRRL boxR10RLRLLLRRL = true := by decide +kernel

theorem areaR10RLRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLLLRRL boxR10RLRLLLRRL).symm.trans geometryR10RLRLLLRRL) hit

def boxR10RLRLLLRRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLRLLLRRRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLRLLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRLLLRRRL : EfficientHigh.check ruleR10RLRLLLRRRL boxR10RLRLLLRRRL = true := by decide +kernel

theorem areaR10RLRLLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLLLRRRL boxR10RLRLLLRRRL).symm.trans geometryR10RLRLLLRRRL) hit

def boxR10RLRLLLRRRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLRLLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLRLLLRRRR : EfficientHigh.check ruleR10RLRLLLRRRR boxR10RLRLLLRRRR = true := by decide +kernel

theorem areaR10RLRLLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLLLRRRR boxR10RLRLLLRRRR).symm.trans geometryR10RLRLLLRRRR) hit

theorem areaR10RLRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLLLRRR 6 hit with left | right
  · exact areaR10RLRLLLRRRL p w left
  · exact areaR10RLRLLLRRRR p w right

theorem areaR10RLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLLLRR 4 hit with left | right
  · exact areaR10RLRLLLRRL p w left
  · exact areaR10RLRLLLRRR p w right

theorem areaR10RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLLLR 8 hit with left | right
  · exact areaR10RLRLLLRL p w left
  · exact areaR10RLRLLLRR p w right

theorem areaR10RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLLL 7 hit with left | right
  · exact areaR10RLRLLLL p w left
  · exact areaR10RLRLLLR p w right

def boxR10RLRLLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRLLR : EfficientHigh.check ruleR10RLRLLR boxR10RLRLLR = true := by decide +kernel

theorem areaR10RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLLR boxR10RLRLLR).symm.trans geometryR10RLRLLR) hit

theorem areaR10RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLL 5 hit with left | right
  · exact areaR10RLRLLL p w left
  · exact areaR10RLRLLR p w right

def boxR10RLRLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLRLL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10RLRLRLL : FullHigh.Rule := .corner [⟨⟨36739005941879040,[6, 4, 0, 2, 10, 3, 1]⟩,.terminal⟩,⟨⟨35318588096048896,[6, 4, 0, 9, 2, 3, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR10RLRLRLL : EfficientHigh.check ruleR10RLRLRLL boxR10RLRLRLL = true := by decide +kernel

theorem areaR10RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLRLL boxR10RLRLRLL).symm.trans geometryR10RLRLRLL) hit

def boxR10RLRLRLR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RLRLRLRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRLRLRL : EfficientHigh.check ruleR10RLRLRLRL boxR10RLRLRLRL = true := by decide +kernel

theorem areaR10RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLRLRL boxR10RLRLRLRL).symm.trans geometryR10RLRLRLRL) hit

def boxR10RLRLRLRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLRLRLRRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4036351166030806),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRLRLRRL : EfficientHigh.check ruleR10RLRLRLRRL boxR10RLRLRLRRL = true := by decide +kernel

theorem areaR10RLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLRLRRL boxR10RLRLRLRRL).symm.trans geometryR10RLRLRLRRL) hit

def boxR10RLRLRLRRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLRLRLRRRL : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLRLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR10RLRLRLRRRL : EfficientHigh.check ruleR10RLRLRLRRRL boxR10RLRLRLRRRL = true := by decide +kernel

theorem areaR10RLRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLRLRRRL boxR10RLRLRLRRRL).symm.trans geometryR10RLRLRLRRRL) hit

def boxR10RLRLRLRRRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLRLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLRLRLRRRR : EfficientHigh.check ruleR10RLRLRLRRRR boxR10RLRLRLRRRR = true := by decide +kernel

theorem areaR10RLRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLRLRRRR boxR10RLRLRLRRRR).symm.trans geometryR10RLRLRLRRRR) hit

theorem areaR10RLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLRLRRR 6 hit with left | right
  · exact areaR10RLRLRLRRRL p w left
  · exact areaR10RLRLRLRRRR p w right

theorem areaR10RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLRLRR 4 hit with left | right
  · exact areaR10RLRLRLRRL p w left
  · exact areaR10RLRLRLRRR p w right

theorem areaR10RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLRLR 8 hit with left | right
  · exact areaR10RLRLRLRL p w left
  · exact areaR10RLRLRLRR p w right

theorem areaR10RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLRL 7 hit with left | right
  · exact areaR10RLRLRLL p w left
  · exact areaR10RLRLRLR p w right

def boxR10RLRLRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRLRR : EfficientHigh.check ruleR10RLRLRR boxR10RLRLRR = true := by decide +kernel

theorem areaR10RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLRR boxR10RLRLRR).symm.trans geometryR10RLRLRR) hit

theorem areaR10RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRLR 5 hit with left | right
  · exact areaR10RLRLRL p w left
  · exact areaR10RLRLRR p w right

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRL 3 hit with left | right
  · exact areaR10RLRLL p w left
  · exact areaR10RLRLR p w right

def boxR10RLRR : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRR : EfficientHigh.check ruleR10RLRR boxR10RLRR = true := by decide +kernel

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRR boxR10RLRR).symm.trans geometryR10RLRR) hit

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 2 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(13598483966856391,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (380,202,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,3767261088295419),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLLL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨44591225404970240,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨27466368632957696,[6, 4, 0, 9, 8, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11RLLR : EfficientHigh.check ruleR11RLLR boxR11RLLR = true := by decide +kernel

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLR boxR11RLLR).symm.trans geometryR11RLLR) hit

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 2 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,14148475504056880),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLRL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLRLL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLRLLL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def ruleR11RLRLLL : FullHigh.Rule := .corner [⟨⟨22622196427113216,[4, 0, 9, 8, 10, 3, 1, 6]⟩,.terminal⟩,⟨⟨42456221568078848,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨6979176042735872,[4, 0, 8, 10, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11RLRLLL : EfficientHigh.check ruleR11RLRLLL boxR11RLRLLL = true := by decide +kernel

theorem areaR11RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLLL boxR11RLRLLL).symm.trans geometryR11RLRLLL) hit

def boxR11RLRLLR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RLRLLR : FullHigh.Rule := .corner [⟨⟨22389908699074304,[6, 4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨44591225404970496,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5076459933883136,[1, 6, 4, 0, 8, 10]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR11RLRLLR : EfficientHigh.check ruleR11RLRLLR boxR11RLRLLR = true := by decide +kernel

theorem areaR11RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLLR boxR11RLRLLR).symm.trans geometryR11RLRLLR) hit

theorem areaR11RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLL 7 hit with left | right
  · exact areaR11RLRLLL p w left
  · exact areaR11RLRLLR p w right

def boxR11RLRLR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLRLRL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]

def ruleR11RLRLRL : FullHigh.Rule := .corner [⟨⟨22865872828685824,[6, 4, 0, 9, 8, 10, 3, 1]⟩,.terminal⟩,⟨⟨42456221568078848,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨6735499641163264,[6, 4, 0, 8, 10, 3, 1]⟩,.terminal⟩] .done

theorem geometryR11RLRLRL : EfficientHigh.check ruleR11RLRLRL boxR11RLRLRL = true := by decide +kernel

theorem areaR11RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRL boxR11RLRLRL).symm.trans geometryR11RLRLRL) hit

def boxR11RLRLRR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RLRLRRL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RLRLRRLL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRRLL : EfficientHigh.check ruleR11RLRLRRLL boxR11RLRLRRLL = true := by decide +kernel

theorem areaR11RLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRLL boxR11RLRLRRLL).symm.trans geometryR11RLRLRRLL) hit

def boxR11RLRLRRLR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RLRLRRLRL : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4036351166030806),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLRLRRLRL : EfficientHigh.check ruleR11RLRLRRLRL boxR11RLRLRRLRL = true := by decide +kernel

theorem areaR11RLRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRLRL boxR11RLRLRRLRL).symm.trans geometryR11RLRLRRLRL) hit

def boxR11RLRLRRLRR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RLRLRRLRRL : Box := [(2358079250676146,2947599063345182),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RLRLRRLRRLL : Box := [(2358079250676146,2947599063345182),(134410517288540364,137947636164554584),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RLRLRRLRRLLL : Box := [(2358079250676146,2947599063345182),(134410517288540364,137947636164554584),(0,3537118876014220),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLRLRRLRRLLL : FullHigh.Rule := .corner [⟨⟨44351182707535104,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨27706411330392832,[6, 4, 0, 9, 8, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR11RLRLRRLRRLLL : EfficientHigh.check ruleR11RLRLRRLRRLLL boxR11RLRLRRLRRLLL = true := by decide +kernel

theorem areaR11RLRLRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRLRRLLL boxR11RLRLRRLRRLLL).symm.trans geometryR11RLRLRRLRRLLL) hit

def boxR11RLRLRRLRRLLR : Box := [(2358079250676146,2947599063345182),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLRLRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRRLRRLLR : EfficientHigh.check ruleR11RLRLRRLRRLLR boxR11RLRLRRLRRLLR = true := by decide +kernel

theorem areaR11RLRLRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRLRRLLR boxR11RLRLRRLRRLLR).symm.trans geometryR11RLRLRRLRRLLR) hit

theorem areaR11RLRLRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRRLRRLL 2 hit with left | right
  · exact areaR11RLRLRRLRRLLL p w left
  · exact areaR11RLRLRRLRRLLR p w right

def boxR11RLRLRRLRRLR : Box := [(2358079250676146,2947599063345182),(137947636164554584,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLRLRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRRLRRLR : EfficientHigh.check ruleR11RLRLRRLRRLR boxR11RLRLRRLRRLR = true := by decide +kernel

theorem areaR11RLRLRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRLRRLR boxR11RLRLRRLRRLR).symm.trans geometryR11RLRLRRLRRLR) hit

theorem areaR11RLRLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRRLRRL 1 hit with left | right
  · exact areaR11RLRLRRLRRLL p w left
  · exact areaR11RLRLRRLRRLR p w right

def boxR11RLRLRRLRRR : Box := [(2947599063345182,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(10878787173485113,13193794107220581),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLRLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLRLRRLRRR : EfficientHigh.check ruleR11RLRLRRLRRR boxR11RLRLRRLRRR = true := by decide +kernel

theorem areaR11RLRLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRLRRR boxR11RLRLRRLRRR).symm.trans geometryR11RLRLRRLRRR) hit

theorem areaR11RLRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRRLRR 0 hit with left | right
  · exact areaR11RLRLRRLRRL p w left
  · exact areaR11RLRLRRLRRR p w right

theorem areaR11RLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRRLR 4 hit with left | right
  · exact areaR11RLRLRRLRL p w left
  · exact areaR11RLRLRRLRR p w right

theorem areaR11RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRRL 8 hit with left | right
  · exact areaR11RLRLRRLL p w left
  · exact areaR11RLRLRRLR p w right

def boxR11RLRLRRR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(13193794107220581,15508801040956049),(5530530590529847,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRRR : EfficientHigh.check ruleR11RLRLRRR boxR11RLRLRRR = true := by decide +kernel

theorem areaR11RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRRR boxR11RLRLRRR).symm.trans geometryR11RLRLRRR) hit

theorem areaR11RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRR 5 hit with left | right
  · exact areaR11RLRLRRL p w left
  · exact areaR11RLRLRRR p w right

theorem areaR11RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLR 7 hit with left | right
  · exact areaR11RLRLRL p w left
  · exact areaR11RLRLRR p w right

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRL 3 hit with left | right
  · exact areaR11RLRLL p w left
  · exact areaR11RLRLR p w right

def boxR11RLRR : Box := [(2358079250676146,3537118876014219),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 2 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(3537118876014219,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(13598483966856391,14958332363542030),(3767261088295419,4305441243766194),(10878787173485113,15508801040956049),(5530530590529847,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (380,202,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,5439393586742556),(-3664798792453189,0)]

def boxR12L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,2719696793371278),(-3664798792453189,0)]

def boxR12LL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4036351166030806),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,2719696793371278),(-3664798792453189,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,2719696793371278),(-3664798792453189,0)]

def boxR12LRL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,2719696793371278),(-3664798792453189,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨36979854092833792,[1, 6, 4, 0, 2, 10, 3]⟩,.terminal⟩,⟨⟨35077739945094144,[6, 4, 0, 9, 2, 3, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit

def boxR12LRR : Box := [(2947599063345182,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(0,2719696793371278),(-3664798792453189,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 0 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-3664798792453189,0)]

def boxR12RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(3767261088295419,4036351166030806),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-3664798792453189,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-3664798792453189,0)]

def boxR12RRL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-3664798792453189,0)]

def boxR12RRLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-3664798792453189,-1832399396226595)]

def ruleR12RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLL : EfficientHigh.check ruleR12RRLL boxR12RRLL = true := by decide +kernel

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLL boxR12RRLL).symm.trans geometryR12RRLL) hit

def boxR12RRLR : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRLLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(0,7074237752028440),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLRLLL : EfficientHigh.check ruleR12RRLRLLL boxR12RRLRLLL = true := by decide +kernel

theorem areaR12RRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRLLL boxR12RRLRLLL).symm.trans geometryR12RRLRLLL) hit

def boxR12RRLRLLR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,7074237752028440),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRLLRL : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,3537118876014220),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (2,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) .done)))

theorem geometryR12RRLRLLRL : EfficientHigh.check ruleR12RRLRLLRL boxR12RRLRLLRL = true := by decide +kernel

theorem areaR12RRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRLLRL boxR12RRLRLLRL).symm.trans geometryR12RRLRLLRL) hit

def boxR12RRLRLLRR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR12RRLRLLRR : EfficientHigh.check ruleR12RRLRLLRR boxR12RRLRLLRR = true := by decide +kernel

theorem areaR12RRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRLLRR boxR12RRLRLLRR).symm.trans geometryR12RRLRLLRR) hit

theorem areaR12RRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRLLR 2 hit with left | right
  · exact areaR12RRLRLLRL p w left
  · exact areaR12RRLRLLRR p w right

theorem areaR12RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRLL 1 hit with left | right
  · exact areaR12RRLRLLL p w left
  · exact areaR12RRLRLLR p w right

def boxR12RRLRLR : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15298294462713439),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(5926296477432031,7547151711097868),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRLRLR : EfficientHigh.check ruleR12RRLRLR boxR12RRLRLR = true := by decide +kernel

theorem areaR12RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRLR boxR12RRLRLR).symm.trans geometryR12RRLRLR) hit

theorem areaR12RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRL 6 hit with left | right
  · exact areaR12RRLRLL p w left
  · exact areaR12RRLRLR p w right

def boxR12RRLRR : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRRL : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRRLL : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(0,7074237752028440),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLRRLL : EfficientHigh.check ruleR12RRLRRLL boxR12RRLRRLL = true := by decide +kernel

theorem areaR12RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRLL boxR12RRLRRLL).symm.trans geometryR12RRLRRLL) hit

def boxR12RRLRRLR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,7074237752028440),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def boxR12RRLRRLRL : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(0,3537118876014220),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLRRLRL : EfficientHigh.check ruleR12RRLRRLRL boxR12RRLRRLRL = true := by decide +kernel

theorem areaR12RRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRLRL boxR12RRLRRLRL).symm.trans geometryR12RRLRRLRL) hit

def boxR12RRLRRLRR : Box := [(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,5926296477432031),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR12RRLRRLRR : EfficientHigh.check ruleR12RRLRRLRR boxR12RRLRRLRR = true := by decide +kernel

theorem areaR12RRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRLRR boxR12RRLRRLRR).symm.trans geometryR12RRLRRLRR) hit

theorem areaR12RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRLR 2 hit with left | right
  · exact areaR12RRLRRLRL p w left
  · exact areaR12RRLRRLRR p w right

theorem areaR12RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRL 1 hit with left | right
  · exact areaR12RRLRRLL p w left
  · exact areaR12RRLRRLR p w right

def boxR12RRLRRR : Box := [(2358079250676146,2947599063345182),(120262041784483484,127336279536511924),(0,7074237752028440),(15298294462713439,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(5926296477432031,7547151711097868),(2719696793371278,5439393586742556),(-1832399396226595,0)]

def ruleR12RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRLRRR : EfficientHigh.check ruleR12RRLRRR boxR12RRLRRR = true := by decide +kernel

theorem areaR12RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRR boxR12RRLRRR).symm.trans geometryR12RRLRRR) hit

theorem areaR12RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRR 6 hit with left | right
  · exact areaR12RRLRRL p w left
  · exact areaR12RRLRRR p w right

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLR 3 hit with left | right
  · exact areaR12RRLRL p w left
  · exact areaR12RRLRR p w right

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 8 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(2947599063345182,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,15638256561884849),(4036351166030806,4305441243766194),(10878787173485113,14054507296196853),(4305441243766194,7547151711097868),(2719696793371278,5439393586742556),(-3664798792453189,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (380,203,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,14881665785645452),(2345371643575080,4305441243766194),(5439393586742556,10023853363838654),(-4305441243766195,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (380,203,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(2505958477072065,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (380,203,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4928602522765598,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,3767261088295419),(5439393586742556,10878787173485113),(4928602522765598,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4928602522765598,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (380,217,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0380B000
