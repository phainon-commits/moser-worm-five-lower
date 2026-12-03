import Dec03.CloudFourTree23024Partn0
import Dec03.CloudFourTree23024Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23024
def cn : Cut := ⟨23024,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4340335133679060),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-2719696793371279) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree23024
