import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception19
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxWholeL : Box := [(56593902016227524,57772941641565597),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxWholeRL : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleWholeRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryWholeRL : EfficientHigh.check ruleWholeRL boxWholeRL = true := by decide +kernel

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRL boxWholeRL).symm.trans geometryWholeRL) hit

def boxWholeRR : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxWholeRRL : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(0,4305441243766194)]

def boxWholeRRLL : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]

def ruleWholeRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryWholeRRLL : EfficientHigh.check ruleWholeRRLL boxWholeRRLL = true := by decide +kernel

theorem areaWholeRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRRLL boxWholeRRLL).symm.trans geometryWholeRRLL) hit

def boxWholeRRLR : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleWholeRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryWholeRRLR : EfficientHigh.check ruleWholeRRLR boxWholeRRLR = true := by decide +kernel

theorem areaWholeRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRRLR boxWholeRRLR).symm.trans geometryWholeRRLR) hit

theorem areaWholeRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRRL 8 hit with left | right
  · exact areaWholeRRLL p w left
  · exact areaWholeRRLR p w right

def boxWholeRRR : Box := [(57772941641565597,58951981266903670),(321877817717294032,325414936593308252),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleWholeRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryWholeRRR : EfficientHigh.check ruleWholeRRR boxWholeRRR = true := by decide +kernel

theorem areaWholeRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRRR boxWholeRRR).symm.trans geometryWholeRRR) hit

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRR 7 hit with left | right
  · exact areaWholeRRL p w left
  · exact areaWholeRRR p w right

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 4 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 0 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (723,482,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception19
