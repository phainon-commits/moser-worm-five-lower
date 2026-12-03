import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0366B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(-2719696793371279,0),(1008785419828720,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (366,9452,10,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (366,9452,11,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(451270770725689,2945332178734122),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(13638402793089493,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (366,9452,13,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (366,9452,14,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11614984479675876),(0,5439393586742556),(3975960777331530,8610882487532388),(-2719696793371279,0),(4305441243766194,5381801554707742)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (366,9464,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(12969435878718806,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3229080932824645,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,3455694860314526)]

def boxR05L : Box := [(12969435878718806,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3229080932824645,3498171010560032),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,3455694860314526)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(12969435878718806,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,3455694860314526)]

def boxR05RL : Box := [(12969435878718806,13558955691387843),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,3455694860314526)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(13558955691387843,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,3455694860314526)]

def boxR05RRL : Box := [(13558955691387843,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,1727847430157263)]

def boxR05RRLL : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,1727847430157263)]

def boxR05RRLLL : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(0,3537118876014220),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,1727847430157263)]

def ruleR05RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RRLLL : EfficientHigh.check ruleR05RRLLL boxR05RRLLL = true := by decide +kernel

theorem areaR05RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLL boxR05RRLLL).symm.trans geometryR05RRLLL) hit

def boxR05RRLLR : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,1727847430157263)]

def boxR05RRLLRL : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,-1359848396685640),(0,1727847430157263)]

def ruleR05RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRL : EfficientHigh.check ruleR05RRLLRL boxR05RRLLRL = true := by decide +kernel

theorem areaR05RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRL boxR05RRLLRL).symm.trans geometryR05RRLLRL) hit

def boxR05RRLLRR : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-1359848396685640,0),(0,1727847430157263)]

def boxR05RRLLRRL : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,1359848396685639),(4394265198784867,6458161865649291),(-1359848396685640,0),(0,1727847430157263)]

def boxR05RRLLRRLL : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,1359848396685639),(4394265198784867,5426213532217079),(-1359848396685640,0),(0,1727847430157263)]

def ruleR05RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRRLL : EfficientHigh.check ruleR05RRLLRRLL boxR05RRLLRRLL = true := by decide +kernel

theorem areaR05RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRRLL boxR05RRLLRRLL).symm.trans geometryR05RRLLRRLL) hit

def boxR05RRLLRRLR : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,1359848396685639),(5426213532217079,6458161865649291),(-1359848396685640,0),(0,1727847430157263)]

def ruleR05RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RRLLRRLR : EfficientHigh.check ruleR05RRLLRRLR boxR05RRLLRRLR = true := by decide +kernel

theorem areaR05RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRRLR boxR05RRLLRRLR).symm.trans geometryR05RRLLRRLR) hit

theorem areaR05RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRRL 6 hit with left | right
  · exact areaR05RRLLRRLL p w left
  · exact areaR05RRLLRRLR p w right

def boxR05RRLLRRR : Box := [(13558955691387843,14148475504056880),(141484755040568805,145021873916583025),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(1359848396685639,2719696793371278),(4394265198784867,6458161865649291),(-1359848396685640,0),(0,1727847430157263)]

def ruleR05RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLLRRR : EfficientHigh.check ruleR05RRLLRRR boxR05RRLLRRR = true := by decide +kernel

theorem areaR05RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLLRRR boxR05RRLLRRR).symm.trans geometryR05RRLLRRR) hit

theorem areaR05RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLRR 5 hit with left | right
  · exact areaR05RRLLRRL p w left
  · exact areaR05RRLLRRR p w right

theorem areaR05RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLLR 7 hit with left | right
  · exact areaR05RRLLRL p w left
  · exact areaR05RRLLRR p w right

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRLL 2 hit with left | right
  · exact areaR05RRLLL p w left
  · exact areaR05RRLLR p w right

def boxR05RRLR : Box := [(13558955691387843,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(0,1727847430157263)]

def ruleR05RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RRLR : EfficientHigh.check ruleR05RRLR boxR05RRLR = true := by decide +kernel

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLR boxR05RRLR).symm.trans geometryR05RRLR) hit

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 1 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(13558955691387843,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,5779355685913965),(3498171010560032,3767261088295419),(0,2719696793371278),(4394265198784867,6458161865649291),(-2719696793371279,0),(1727847430157263,3455694860314526)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (366,9684,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,8159090380113834),(4036351166030806,4305441243766194),(0,1359848396685639),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,8159090380113834),(4036351166030806,4305441243766194),(0,679924198342819),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,6799241983428195),(4036351166030806,4305441243766194),(0,679924198342819),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨13168811146813696,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22275620064718592,[0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22966007744182784,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨13647155082212864,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(6799241983428195,8159090380113834),(4036351166030806,4305441243766194),(0,679924198342819),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨45489459600951552,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨3588525062711296,[0, 8, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨22979609374265088,[4, 12, 0, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,8159090380113834),(4036351166030806,4305441243766194),(679924198342819,1359848396685639),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨13168811146813696,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22275620064718592,[0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22966007744182784,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨13647155082212864,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (366,9709,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(5439393586742556,10878787173485113),(4176735572175349,8610882487532388),(-5439393586742557,0),(0,7909697966284656)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (366,9729,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08RRL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08RRLL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08RRLLL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLLL : EfficientHigh.check ruleR08RRLLL boxR08RRLLL = true := by decide +kernel

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLL boxR08RRLLL).symm.trans geometryR08RRLLL) hit

def boxR08RRLLR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08RRLLRL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08RRLLRLL : Box := [(11790396253380733,12969435878718806),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLLRLL : EfficientHigh.check ruleR08RRLLRLL boxR08RRLLRLL = true := by decide +kernel

theorem areaR08RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLL boxR08RRLLRLL).symm.trans geometryR08RRLLRLL) hit

def boxR08RRLLRLR : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08RRLLRLRL : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165087146171886,5387984816852137),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RRLLRLRL : EfficientHigh.check ruleR08RRLLRLRL boxR08RRLLRLRL = true := by decide +kernel

theorem areaR08RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLRL boxR08RRLLRLRL).symm.trans geometryR08RRLLRLRL) hit

def boxR08RRLLRLRR : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(5387984816852137,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RRLLRLRR : EfficientHigh.check ruleR08RRLLRLRR boxR08RRLLRLRR = true := by decide +kernel

theorem areaR08RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLRR boxR08RRLLRLRR).symm.trans geometryR08RRLLRLRR) hit

theorem areaR08RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRLR 6 hit with left | right
  · exact areaR08RRLLRLRL p w left
  · exact areaR08RRLLRLRR p w right

theorem areaR08RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRL 0 hit with left | right
  · exact areaR08RRLLRLL p w left
  · exact areaR08RRLLRLR p w right

def boxR08RRLLRR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR08RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRLLRR : EfficientHigh.check ruleR08RRLLRR boxR08RRLLRR = true := by decide +kernel

theorem areaR08RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRR boxR08RRLLRR).symm.trans geometryR08RRLLRR) hit

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLR 3 hit with left | right
  · exact areaR08RRLLRL p w left
  · exact areaR08RRLLRR p w right

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 4 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 8 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(2165087146171886,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (366,9729,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RRL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RRLL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RRLLL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRLLL : EfficientHigh.check ruleR09RRLLL boxR09RRLLL = true := by decide +kernel

theorem areaR09RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLL boxR09RRLLL).symm.trans geometryR09RRLLL) hit

def boxR09RRLLR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RRLLRL : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RRLLRLL : Box := [(11790396253380733,12969435878718806),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRLLRLL : EfficientHigh.check ruleR09RRLLRLL boxR09RRLLRLL = true := by decide +kernel

theorem areaR09RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLL boxR09RRLLRLL).symm.trans geometryR09RRLLRLL) hit

def boxR09RRLLRLR : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RRLLRLRL : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2165261525549458,5388072006540923),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRLRL : EfficientHigh.check ruleR09RRLLRLRL boxR09RRLLRLRL = true := by decide +kernel

theorem areaR09RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLRL boxR09RRLLRLRL).symm.trans geometryR09RRLLRLRL) hit

def boxR09RRLLRLRR : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(5388072006540923,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRLRR : EfficientHigh.check ruleR09RRLLRLRR boxR09RRLLRLRR = true := by decide +kernel

theorem areaR09RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRLRR boxR09RRLLRLRR).symm.trans geometryR09RRLLRLRR) hit

theorem areaR09RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRLR 6 hit with left | right
  · exact areaR09RRLLRLRL p w left
  · exact areaR09RRLLRLRR p w right

theorem areaR09RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRL 0 hit with left | right
  · exact areaR09RRLLRLL p w left
  · exact areaR09RRLLRLR p w right

def boxR09RRLLRR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRLLRR : EfficientHigh.check ruleR09RRLLRR boxR09RRLLRR = true := by decide +kernel

theorem areaR09RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRR boxR09RRLLRR).symm.trans geometryR09RRLLRR) hit

theorem areaR09RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLR 3 hit with left | right
  · exact areaR09RRLLRL p w left
  · exact areaR09RRLLRR p w right

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLL 4 hit with left | right
  · exact areaR09RRLLL p w left
  · exact areaR09RRLLR p w right

def boxR09RRLR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2165261525549458,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 8 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(2165261525549458,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)) .done))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (366,9729,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14025597789468836),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,10878787173485113),(8610882487532388,14025597789468836),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14025597789468836),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (366,9729,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14025579054494386),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,10878787173485113),(8610882487532388,14025579054494386),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14025579054494386),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (366,9729,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12RRL : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12RRRL : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,14614010014319390),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 8 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (366,9729,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RRL : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,14613847164156864),(-5439393586742557,0),(0,8610882487532388)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (366,9729,10,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14737995316725916,15327515129394953),(155633230544625685,159170349420639905),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(0,2719696793371278),(7124464026199203,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (366,9736,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14737995316725916,15327515129394953),(155633230544625685,159170349420639905),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(0,2719696793371278),(7071273272008226,8610882487532388),(-2719696793371279,0),(4716890105722,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (366,9736,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0366B003
