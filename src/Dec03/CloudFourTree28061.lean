import Dec03.CloudFourTree28061Partn00
import Dec03.CloudFourTree28061Partn01
import Dec03.CloudFourTree28061Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28061
def cn0 : Cut := ⟨28061,[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-4079545190056918) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-4079545190056918) splitn0 arean00 arean01
def cn : Cut := ⟨28061,[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 4 (10763603109415485) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (10763603109415485) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree28061
