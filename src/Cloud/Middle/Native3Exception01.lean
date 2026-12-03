import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception01
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,4716158501352293),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxWholeL : Box := [(0,4716158501352293),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(0,4716158501352293),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582)]

def boxWholeRL : Box := [(0,4716158501352293),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]

def boxWholeRLL : Box := [(0,2358079250676146),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]

def ruleWholeRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 12, 1, 6, 7, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryWholeRLL : EfficientHigh.check ruleWholeRLL boxWholeRLL = true := by decide +kernel

theorem areaWholeRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLL boxWholeRLL).symm.trans geometryWholeRLL) hit

def boxWholeRLR : Box := [(2358079250676146,4716158501352293),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]

def ruleWholeRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryWholeRLR : EfficientHigh.check ruleWholeRLR boxWholeRLR = true := by decide +kernel

theorem areaWholeRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLR boxWholeRLR).symm.trans geometryWholeRLR) hit

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRL 0 hit with left | right
  · exact areaWholeRLL p w left
  · exact areaWholeRLR p w right

def boxWholeRR : Box := [(0,4716158501352293),(77816615272312842,84890853024341283),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(17221764975064777,21527206218830971),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582)]

def ruleWholeRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryWholeRR : EfficientHigh.check ruleWholeRR boxWholeRR = true := by decide +kernel

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRR boxWholeRR).symm.trans geometryWholeRR) hit

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 8 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 7 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (143,1175,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception01
