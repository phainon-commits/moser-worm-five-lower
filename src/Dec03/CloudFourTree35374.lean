import Dec03.CloudFourTree35374Partn00
import Dec03.CloudFourTree35374Partn01
import Dec03.CloudFourTree35374Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35374
def cn0 : Cut := ⟨35374,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (-19037877553598949) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (-19037877553598949) splitn0 arean00 arean01
def cn : Cut := ⟨35374,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree35374
